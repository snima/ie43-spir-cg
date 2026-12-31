/- Authors: Nima Sahraneshinsamani -/
import Proof.Catalog
import Proof.BudgetAlex

/-! Proof of the operation-level statement in `Challenge.lean` from `Catalog.ie43`. -/

noncomputable section
namespace IE43.Bridge
open Proof Matrix
set_option maxHeartbeats 1000000
variable {m n d : ℕ} {u : ℝ}

def dn (D : Spir.DotNoise u) : Cutoff.DotNoise u := ⟨D.e,D.f,D.first,D.prod,D.sum⟩
def pn (D : Spir.PairNoise n u) : Cutoff.PairNoise n u := ⟨D.e,D.f,D.prod,D.sum⟩

lemma accum_eq (a e f : ℕ → ℝ) (k : ℕ) : Spir.accumulate a e f k = Cutoff.accum a e f k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Spir.accumulate,ih,Cutoff.accum]

lemma dot_eq (D : Spir.DotNoise u) (x y : Vec n) :
    Spir.roundedDot D x y = Cutoff.roundedDot (dn D) x y := accum_eq _ _ _ _

lemma mv_eq (A : Spir.Rect m n) (x : Vec n) (D : Fin m → Spir.DotNoise u) :
    Spir.roundedMatVec A x D = Cutoff.roundedMV A x (fun i => dn (D i)) :=
  funext fun i => dot_eq (D i) (A i) x

lemma axpy_eq (N : Spir.PairNoise n u) (x : Vec n) (a : ℝ) (p : Vec n) :
    Spir.roundedAxpy N x a p = add (add x (smul a p)) (Cutoff.updateError (pn N) x a p) := by
  ext i
  simp only [Spir.roundedAxpy,Cutoff.updateError,add,smul,pn]
  ring

lemma row {a x : Vec n} {i : Fin n} {s : Finset (Fin n)} {t : ℝ}
    (h : Spir.SolveRow a x i u s t) : Catalog.Row a x i u s t := by
  induction h with
  | divide t δ hd hx => exact .finish t δ hd hx
  | subtract j hj t δ η hd he _ ih => exact .subtract j hj t δ η hd he ih

lemma apply_ops {A : Spir.Rect m n} {R : Mat n} {op : ℕ → Vec n → Vec n}
    (h : Spir.FourFactorApply A R u op) : Catalog.Operations A R u op := by
  intro i p
  obtain ⟨x,D,E,hx,hw⟩ := h i p
  refine ⟨x,fun i => dn (D i),fun i => dn (E i),fun i => row (hx i),fun i => ?_⟩
  rw [← mv_eq,← mv_eq]
  exact row (hw i)

/-! ### The Householder loop -/

/-- The first `j` columns are zero below the diagonal. -/
def Reduced (j : ℕ) (C : Spir.Rect d n) := ∀ (i : Fin d) (k : Fin n), k.val < j → k.val < i.val → C i k = 0

lemma step {hd : n ≤ d} (h1 : u ≤ 1) {j : Fin n} {C C' : Spir.Rect d n}
    (red : Reduced j C) (h : Spir.HouseholderStep hd u j C C') :
    Catalog.Stage u C C' ∧ Reduced (j+1) C' := by
  rcases h with ⟨hx,rfl⟩|⟨hx,D,δ,v,hδ,hv,hc,he,hl⟩
  · refine ⟨Or.inl rfl,fun i k hk hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|h
    · exact red i k h hi
    · have hj : k = j := Fin.ext h
      subst hj
      have := congrFun hx i
      have hn : ¬ i < Fin.castLE hd k := by simp only [Fin.lt_def,Fin.val_castLE]; omega
      simpa [hn] using this
  · set piv : Fin d := Fin.castLE hd j with hp
    have pval : piv.val = j.val := rfl
    set x : Vec d := fun i => if i < piv then 0 else C i j with hxd
    set ρ : ℝ := (if 0 ≤ x piv then -1 else 1) * (Real.sqrt (Spir.roundedDot D x x) * (1 + δ)) with hρ
    let f : Vec d := fun i => if i < piv then C i j else 0
    let y : Vec d := fun i => if i = piv then ρ else 0
    have hvz : ∀ i, i < piv → v i = 0 := by
      intro i hi
      have h := hv i
      simp only [hxd,ite_eq_left hi,ite_eq_right hi.ne,sub_self,sub_zero,abs_zero,mul_zero] at h
      exact abs_nonpos_iff.mp h
    have hpos : 0 ≤ Real.sqrt (Spir.roundedDot D x x) * (1 + δ) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith [(abs_le.mp hδ).1])
    have pivot : Catalog.Pivot u v (Cᵀ j) (C'ᵀ j) := by
      refine ⟨f,x,y,dn D,δ,?_,?_,?_,?_,hx,?_,hδ,?_,hv⟩
      · ext i; simp only [transpose_apply,add,f,hxd]; split_ifs <;> simp
      · ext i
        rw [transpose_apply,hc i]
        simp only [add,f,y]
        by_cases hi : i < piv
        · simp [hi,hi.ne]
        · simp [hi]
      · unfold dot; apply Finset.sum_eq_zero; intro i _
        simp only [f,hxd]; split_ifs <;> simp
      · unfold dot; apply Finset.sum_eq_zero; intro i _
        simp only [f]; split_ifs with hi
        · rw [hvz i hi,zero_mul]
        · simp
      · have e : dot x y = x piv * ρ := by simp [dot,y]
        rw [e,hρ]
        split_ifs with h0
        · nlinarith [mul_nonneg h0 hpos]
        · nlinarith [mul_nonneg (le_of_not_ge h0 |> neg_nonneg.mpr) hpos]
      · rw [← dot_eq]
        have e : norm y = |ρ| := by
          simp [norm,normSq,y,ite_pow,Real.sqrt_sq_eq_abs]
        rw [e,hρ,abs_mul,abs_of_nonneg hpos]
        split_ifs <;> simp
    refine ⟨Or.inr ⟨v,⟨j,pivot⟩,fun k => ?_⟩,fun i k hk hi => ?_⟩
    · rcases lt_trichotomy k j with hk|rfl|hk
      · refine Or.inl ⟨funext fun i => he k hk i,?_⟩
        unfold dot; apply Finset.sum_eq_zero; intro i _
        by_cases hi : i < piv
        · rw [hvz i hi,zero_mul]
        · rw [transpose_apply,red i k hk (by
            simp only [Fin.lt_def] at hi hk; omega),mul_zero]
      · exact Or.inr (Or.inl pivot)
      · obtain ⟨E,F,η,N,hη,hN⟩ := hl k hk
        refine Or.inr (Or.inr ⟨dn E,dn F,η,pn N,hη,?_⟩)
        change (fun i => C' i k) = _
        rw [hN,axpy_eq,dot_eq,dot_eq]
        change add (add (Cᵀ k) _) _ = add (sub (Cᵀ k) _) _
        congr 1
        ext i
        simp only [add,sub,smul]
        change _ + -(2 * Cutoff.roundedDot (dn E) v (Cᵀ k) / _ * _) * _ = _
        ring
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h|h
      · rw [he k h i]; exact red i k h hi
      · have hj : k = j := Fin.ext h
        subst hj
        rw [hc i,ite_eq_right (by simp only [Fin.lt_def]; omega),ite_eq_right (by
          intro e; rw [e] at hi; omega)]

lemma qr {hd : n ≤ d} (h1 : u ≤ 1) {B : Spir.Rect d n} {R : Mat n}
    (h : Spir.HouseholderQR hd u B R) : Catalog.QR B R u := by
  obtain ⟨C,h0,hs,hR⟩ := h
  have loop : ∀ j, j ≤ n → Catalog.Stages u B j (C j) ∧ Reduced j (C j) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨h0 ▸ .start,fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ j ih =>
      intro hj
      obtain ⟨p,red⟩ := ih (by omega)
      obtain ⟨one,red'⟩ := step h1 (j:=⟨j,hj⟩) red (hs ⟨j,hj⟩)
      exact ⟨.step p one,red'⟩
  obtain ⟨p,red⟩ := loop n le_rfl
  refine ⟨?_,C n,p,Fin.castLEEmb hd,?_,?_⟩
  · intro i k hk
    rw [hR]
    exact red _ _ k.isLt hk
  · intro i; ext k; exact (hR i k).symm
  · intro i hi
    ext k
    refine red i k k.isLt ?_
    by_contra hlt
    exact hi ⟨⟨i.val,by omega⟩,Fin.ext rfl⟩

/-! ### The CG recurrence -/

def rounding (L : Spir.CGNoise n u) : Cutoff.Rounding n u where
  rho i r := dn (L.rho i r)
  sigma i p q := dn (L.sigma i p q)
  divA := L.divA
  divB := L.divB
  ops k i x a p := pn (L.axpy k i x a p)
  ba := L.boundA
  bb := L.boundB

def st (s : Spir.CGState n) : Cutoff.State n := ⟨s.x,s.r,s.p⟩

lemma cg_eq (L : Spir.CGNoise n u) (hu : 0 < u) (h1 : u ≤ 1) (hn : n*u ≤ 1/2)
    (op : ℕ → Vec n → Vec n) (c : Vec n) (k : ℕ) :
    ((rounding L).arithmetic hu h1 hn).run op c k = st (Spir.cg L op c k) := by
  have rr (i : ℕ) (r : Vec n) : ((rounding L).arithmetic hu h1 hn).rr i r = Spir.rr L i r :=
    (Cutoff.actual_dots _ hu h1 hn op i r r).1.trans (dot_eq _ _ _).symm
  have pq (i : ℕ) (p : Vec n) : ((rounding L).arithmetic hu h1 hn).den op i p = Spir.pq L op i p :=
    (Cutoff.actual_dots _ hu h1 hn op i p p).2.trans (dot_eq _ _ _).symm
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Cutoff.Arithmetic.run,ih,Spir.cg]
    let s := Spir.cg L op c k
    have ha : ((rounding L).arithmetic hu h1 hn).alpha op k (st s) =
        Spir.rr L k s.r / Spir.pq L op k s.p * (1 + L.divA k (Spir.rr L k s.r) (Spir.pq L op k s.p)) := by
      unfold Cutoff.Arithmetic.alpha
      rw [rr,pq]; rfl
    have hr : ((rounding L).arithmetic hu h1 hn).nextR op k (st s) = (Spir.cgStep L op k s).r := by
      unfold Cutoff.Arithmetic.nextR
      rw [ha]
      simp only [Spir.cgStep,axpy_eq]
      congr 1
      ext i
      simp only [sub,add,smul,st]
      ring
    have hb : ((rounding L).arithmetic hu h1 hn).beta op k (st s) =
        Spir.rr L (k+1) (Spir.cgStep L op k s).r / Spir.rr L k s.r *
          (1 + L.divB k (Spir.rr L (k+1) (Spir.cgStep L op k s).r) (Spir.rr L k s.r)) := by
      unfold Cutoff.Arithmetic.beta
      rw [hr,rr,rr]; rfl
    change ((rounding L).arithmetic hu h1 hn).advance op k (st s) = st (Spir.cgStep L op k s)
    unfold Cutoff.Arithmetic.advance
    rw [hr,ha,hb]
    unfold st
    congr 1
    · simp only [Spir.cgStep,axpy_eq]; rfl
    · exact (axpy_eq (L.axpy 2 k (Spir.cgStep L op k s).r _ s.p) _ _ _).symm

lemma limit_eq (m n : ℕ) (κ u : ℝ) :
    LinearBudget.horizon n (Cutoff.app m n*(κ*u)) (Cutoff.dotErr n u) u = Spir.stepLimit m n κ u := rfl

/-- The operation-level theorem with the two-case error bound `fullPrice`. -/
theorem cg_price (hn : 0 < n) (hm : n ≤ m) (hd : n ≤ d) (height : d ≤ n ^ 3)
    {s κ b : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ) (hb : 0 ≤ b)
    (A : Spir.Rect m n) (S : Spir.Rect d m) (B : Spir.Rect d n) (R : Mat n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (hqr : Spir.HouseholderQR hd u B R)
    (small : Spir.dimSmall m n b * (κ * u) ≤ 1)
    (op : ℕ → Vec n → Vec n) (apply : Spir.FourFactorApply A R u op) (L : Spir.CGNoise n u)
    (c c' : Vec n) (input : ∀ i, |c' i - c i| ≤ u * |c i|) :
    let M := (R⁻¹)ᵀ * Aᵀ * A * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ Spir.stepLimit m n κ u ∧
      (k = Spir.stepLimit m n κ u ∨ (Spir.cg L op c' k).r = 0) ∧
      (∀ i < k, (Spir.cg L op c' i).r ≠ 0) ∧
      Spir.stepLimit m n κ u ≤ Nat.ceil (5040 * Real.log (21 / u)) ∧
      (∀ i < k, Spir.pq L op i (Spir.cg L op c' i).p ≠ 0 ∧ Spir.rr L i (Spir.cg L op c' i).r ≠ 0) ∧
      norm (sub (Spir.cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ LinearBudget.fullPrice m n κ u * norm c := by
  intro M
  have K : Catalog.Data A S B s κ u b := ⟨hn,hm,hd,height,hu,hs,hκ,upper,lower,
    fun x => ⟨by linarith [(distortion x).1],by linarith [(distortion x).2]⟩,hb,sketch⟩
  have small' : Catalog.P m n b*(κ*u) ≤ 1 := small
  have ready := Catalog.ready K small'
  obtain ⟨h1,hnu,hg⟩ := LinearBudget.precision hn hm hu ready.rows
  obtain ⟨hR,-,spec,k,y,⟨stop,term,nz⟩,-,-,safe,hy,err⟩ :=
    Catalog.ie43_price K (qr h1 hqr) small' (rounding L) op (apply_ops apply) c c' input
  have hM : Cutoff.normal A R = M := by
    simp only [Cutoff.normal,Cutoff.pre,transpose_mul,M,Matrix.mul_assoc]
  have hdet : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    intro a a' h
    rw [← hM] at h
    have e := congrArg (Proof.Minv spec.2.2.1) h
    change Minv _ (matVec _ a) = Minv _ (matVec _ a') at e
    rwa [Minv_matVec spec,Minv_matVec spec] at e
  have sol : M⁻¹ *ᵥ c = y := by
    rw [← hy,hM]
    change M⁻¹ *ᵥ (M *ᵥ y) = y
    rw [mulVec_mulVec,nonsing_inv_mul M hdet,one_mulVec]
  unfold LinearBudget.alg at term nz safe err
  simp only [cg_eq] at term nz safe err
  refine ⟨hR,hdet,k,stop,term,nz,?_,?_,?_⟩
  · exact (LinearBudget.horizon_bounds n (by unfold Cutoff.app; positivity) hu hg
      ((LinearBudget.effective m n hκ hu).trans ready.budget)).1
  · intro i hi
    have h := safe i hi
    simp only [cg_eq] at h
    have a := (Cutoff.actual_dots (rounding L) hu h1 hnu op i (Spir.cg L op c' i).p (Spir.cg L op c' i).r)
    exact ⟨fun e => h.1 (a.2.trans ((dot_eq _ _ _).symm.trans e)),
      fun e => h.2 (a.1.trans ((dot_eq _ _ _).symm.trans e))⟩
  · rw [sol]; exact err

theorem cg_inner_solver (hn : 0 < n) (hm : n ≤ m) (hd : n ≤ d) (height : d ≤ n ^ 3)
    {s κ b : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ) (hb : 0 ≤ b)
    (A : Spir.Rect m n) (S : Spir.Rect d m) (B : Spir.Rect d n) (R : Mat n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (hqr : Spir.HouseholderQR hd u B R)
    (small : Spir.dimSmall m n b * (κ * u) ≤ 1)
    (op : ℕ → Vec n → Vec n) (apply : Spir.FourFactorApply A R u op) (L : Spir.CGNoise n u)
    (c c' : Vec n) (input : ∀ i, |c' i - c i| ≤ u * |c i|) :
    let M := (R⁻¹)ᵀ * Aᵀ * A * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ Spir.stepLimit m n κ u ∧
      (k = Spir.stepLimit m n κ u ∨ (Spir.cg L op c' k).r = 0) ∧
      (∀ i < k, (Spir.cg L op c' i).r ≠ 0) ∧
      Spir.stepLimit m n κ u ≤ Nat.ceil (5040 * Real.log (21 / u)) ∧
      (∀ i < k, Spir.pq L op i (Spir.cg L op c' i).p ≠ 0 ∧ Spir.rr L i (Spir.cg L op c' i).r ≠ 0) ∧
      norm (sub (Spir.cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ Spir.dimError m n * (κ * u) * norm c := by
  obtain ⟨a,e,k,f,g,h,i,j,err⟩ := cg_price hn hm hd height hu hs hκ hb A S B R upper lower
    distortion sketch hqr small op apply L c c' input
  exact ⟨a,e,k,f,g,h,i,j,err.trans
    (mul_le_mul_of_nonneg_right (LinearBudget.polynomial_price m n hκ hu) (Proof.norm_nonneg c))⟩

theorem diagonal_example {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 10 ^ 6) (B R : Mat 64)
    (sketch : ∀ x, norm (sub (B *ᵥ x) (Spir.exampleSketch *ᵥ x)) ≤ b * (1 / 2 ^ 53) * norm x)
    (hqr : Spir.HouseholderQR le_rfl (1 / 2 ^ 53) B R)
    (op : ℕ → Vec 64 → Vec 64) (apply : Spir.FourFactorApply (1 : Spir.Rect 64 64) R (1 / 2 ^ 53) op)
    (L : Spir.CGNoise 64 (1 / 2 ^ 53))
    (c c' : Vec 64) (input : ∀ i, |c' i - c i| ≤ 1 / 2 ^ 53 * |c i|) :
    let M := (R⁻¹)ᵀ * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ 44000 ∧
      (k = Spir.stepLimit 64 64 1 (1 / 2 ^ 53) ∨ (Spir.cg L op c' k).r = 0) ∧
      (∀ i < k, (Spir.cg L op c' i).r ≠ 0) ∧
      (∀ i < k, Spir.pq L op i (Spir.cg L op c' i).p ≠ 0 ∧ Spir.rr L i (Spir.cg L op c' i).r ≠ 0) ∧
      norm (sub (Spir.cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ 1 / 30000 * norm c := by
  have one (x : Vec 64) : (1 : Spir.Rect 64 64) *ᵥ x = x := one_mulVec x
  have dist : ∀ x : Vec 64, (1 - 9/10) * norm x ≤ norm (Spir.exampleSketch *ᵥ x) ∧
      norm (Spir.exampleSketch *ᵥ x) ≤ (1 + 9/10) * norm x := by
    intro x
    have h := LinearBudget.Alex.sketch.distortion x
    rw [one] at h
    change norm x/10 ≤ norm (Spir.exampleSketch *ᵥ x) ∧
      norm (Spir.exampleSketch *ᵥ x) ≤ 19/10*norm x at h
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have small : Spir.dimSmall 64 64 b * (1 * (1/2^53)) ≤ 1 := by
    norm_num [Spir.dimSmall,Spir.dimNoise,Spir.dimApply]
    linarith only [hb']
  have key := cg_price (m:=64) (n:=64) (d:=64) (by norm_num) le_rfl le_rfl (by norm_num)
    (u:=1/2^53) (s:=1) (κ:=1) (by norm_num) one_pos le_rfl hb 1 Spir.exampleSketch B R
    (fun x => by rw [one,one_mul]) (fun x => by rw [one])
    (fun x => by rw [one]; exact dist x)
    (fun x => by rw [one,mul_one]; exact sketch x) hqr small op apply L c c' input
  have hM : (R⁻¹)ᵀ * (1 : Spir.Rect 64 64)ᵀ * 1 * R⁻¹ = (R⁻¹)ᵀ * R⁻¹ := by
    rw [transpose_one,Matrix.mul_one,Matrix.mul_one]
  simp only [hM] at key
  obtain ⟨a,e,k,f,g,h,-,j,err⟩ := key
  have lim : Spir.stepLimit 64 64 1 (1/2^53) ≤ 44000 := by
    have hb := LinearBudget.Alex.horizon_bound
    have hh : LinearBudget.count LinearBudget.Alex.l ≤ 200000*64 := by omega
    have e : LinearBudget.horizon 64 (Cutoff.app 64 64*(1*(1/2^53)))
        (Cutoff.dotErr 64 (1/2^53)) (1/2^53) = LinearBudget.count LinearBudget.Alex.l := by
      change (if LinearBudget.count LinearBudget.Alex.l ≤ 200000*64 then _ else _) = _
      rw [ite_eq_left hh]
      rfl
    rw [← limit_eq,e]; exact hb
  exact ⟨a,e,k,f.trans lim,g,h,j,err.trans
    (mul_le_mul_of_nonneg_right LinearBudget.Alex.price_bound (Proof.norm_nonneg c))⟩

/-! ### The hypotheses can be met

With all relative errors zero, every Householder step has a result, and substitution with
nonzero pivots returns the exact solution. -/

lemma step_exists (hd : n ≤ d) (hu : 0 ≤ u) (j : Fin n) (C : Spir.Rect d n) :
    ∃ C', Spir.HouseholderStep hd u j C C' := by
  let z : Spir.DotNoise u := ⟨0,0,rfl,fun _ => by simpa using hu,fun _ => by simpa using hu⟩
  let N : Spir.PairNoise d u := ⟨0,0,fun _ => by simpa using hu,fun _ => by simpa using hu⟩
  let piv : Fin d := Fin.castLE hd j
  let x : Vec d := fun i => if i < piv then 0 else C i j
  by_cases hx : x = 0
  · exact ⟨C,Or.inl ⟨hx,rfl⟩⟩
  let ρ := (if 0 ≤ x piv then -1 else 1) * (Real.sqrt (Spir.roundedDot z x x) * (1 + 0))
  let v : Vec d := fun i => x i - if i = piv then ρ else 0
  let C' : Spir.Rect d n := fun i k =>
    if k < j then C i k
    else if k = j then (if i < piv then C i j else if i = piv then ρ else 0)
    else Spir.roundedAxpy N (fun i => C i k)
      (-(2 * Spir.roundedDot z v (fun i => C i k) / Spir.roundedDot z v v * (1 + 0))) v i
  refine ⟨C',Or.inr ⟨hx,z,0,v,by simpa using hu,?_,?_,?_,?_⟩⟩
  · intro i
    have e : v i - (x i - if i = piv then ρ else 0) = 0 := sub_self _
    change |v i - (x i - if i = piv then ρ else 0)| ≤ _
    rw [e,abs_zero]
    exact mul_nonneg hu (abs_nonneg _)
  · intro i; simp [C',piv,ρ,x]
  · intro k hk i; simp [C',hk]
  · intro k hk
    refine ⟨z,z,0,N,by simpa using hu,?_⟩
    ext i
    simp [C',hk.not_gt,hk.ne']

lemma qr_exists (hd : n ≤ d) (hu : 0 ≤ u) (B : Spir.Rect d n) :
    ∃ R, Spir.HouseholderQR hd u B R := by
  classical
  choose f hf using fun j C => step_exists (u:=u) hd hu j C
  let C : ℕ → Spir.Rect d n := fun j =>
    Nat.rec B (fun j C => if h : j < n then f ⟨j,h⟩ C else C) j
  refine ⟨fun i k => C n (Fin.castLE hd i) k,C,rfl,fun j => ?_,fun _ _ => rfl⟩
  have e : C (j+1) = f j (C j) := by
    change (if h : j.val < n then f ⟨j,h⟩ (C j) else C j) = _
    simp [j.isLt]
  rw [e]; exact hf j (C j)

lemma solve_exists (hu : 0 ≤ u) {T : Mat n} (hT : ∀ i, T i i ≠ 0) (x : Vec n) :
    Spir.RoundedSolve T (T *ᵥ x) x u := by
  intro i
  have key : ∀ s : Finset (Fin n), i ∉ s →
      Spir.SolveRow (T i) x i u (insert i s) (T i i * x i + ∑ j ∈ s, T i j * x j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      have h := Spir.SolveRow.divide (a:=T i) (x:=x) (i:=i) (u:=u) (T i i * x i) 0
        (by simpa using hu) (by field_simp [hT i]; ring)
      simpa using h
    | insert j s hj ih =>
      intro hi
      rw [Finset.mem_insert,not_or] at hi
      rw [Finset.insert_comm]
      refine .subtract j ?_ _ 0 0 (by simpa using hu) (by simpa using hu) ?_
      · rw [Finset.mem_insert,not_or]; exact ⟨fun e => hi.1 e.symm,hj⟩
      · convert ih hi.2 using 1
        rw [Finset.sum_insert hj]; ring
  have h := key (Finset.univ.erase i) (Finset.notMem_erase i _)
  rw [Finset.insert_erase (Finset.mem_univ i),
    Finset.add_sum_erase _ (fun j => T i j * x j) (Finset.mem_univ i)] at h
  exact h

end IE43.Bridge
