/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetUniform

/-! Proof of the statement from standard error bounds in `Challenge.lean`. -/

noncomputable section
namespace IE43.Stable
open Proof Matrix Cutoff LinearBudget
set_option maxHeartbeats 1000000
variable {m n d : ℕ} {u s κ a b g q : ℝ}

/-! ### The computed CG recurrence -/

def rel (z w : ℝ) : ℝ := if w = 0 then 0 else z/w-1

lemma rel_bound {z w : ℝ} (hu : 0 ≤ u) (h : |z - w| ≤ u*|w|) : |rel z w| ≤ u := by
  unfold rel
  split_ifs with h0
  · simpa using hu
  · rw [show z/w-1 = (z-w)/w by field_simp,abs_div,div_le_iff₀ (abs_pos.mpr h0)]
    exact h

lemma rel_eq {z w : ℝ} (h : |z - w| ≤ u*|w|) : w*(1+rel z w) = z := by
  unfold rel
  split_ifs with h0
  · rw [h0,sub_zero,abs_zero,mul_zero,abs_nonpos_iff] at h
    rw [h0,h,zero_mul]
  · field_simp; ring

def arithmetic (F : Spir.StableCG n g u) (hu : 0 < u) (hg : 1 ≤ g) : Arithmetic n (g*u) u where
  rho i r := rel (F.dot 0 i r r) (normSq r)
  sigma i p q := F.dot 1 i p q - dot p q
  divA i x y := rel (F.quot 0 i x y) (x/y)
  divB i x y := rel (F.quot 1 i x y) (x/y)
  axpy k i x α p := sub (F.update k i x α p) (add x (smul α p))
  br i r := by
    have h := F.dot_bound 0 i r r
    rw [dot_self,mul_assoc,← sq,norm_sq] at h
    have hn : 0 ≤ normSq r := by rw [← norm_sq]; positivity
    unfold rel
    split_ifs with h0
    · rw [abs_zero]; positivity
    · rw [show F.dot 0 i r r/normSq r-1 = (F.dot 0 i r r-normSq r)/normSq r by field_simp,
        abs_div,abs_of_nonneg hn,div_le_iff₀ (lt_of_le_of_ne hn (Ne.symm h0))]
      exact h
  bs i p q := F.dot_bound 1 i p q
  ba i x y := rel_bound hu.le (F.quot_bound 0 i x y)
  bb i x y := rel_bound hu.le (F.quot_bound 1 i x y)
  bv k i x α p := F.update_bound k i x α p

def st (x : Spir.CGState n) : State n := ⟨x.x,x.r,x.p⟩

lemma cg_eq (F : Spir.StableCG n g u) (hu : 0 < u) (hg : 1 ≤ g)
    (op : ℕ → Vec n → Vec n) (c : Vec n) (k : ℕ) :
    (arithmetic F hu hg).run op c k = st (Spir.stableCG F op c k) := by
  have rr (i : ℕ) (r : Vec n) : (arithmetic F hu hg).rr i r = F.dot 0 i r r := by
    have h := F.dot_bound 0 i r r
    rw [dot_self,mul_assoc,← sq,norm_sq] at h
    change normSq r*(1+rel (F.dot 0 i r r) (normSq r)) = _
    unfold rel
    split_ifs with h0
    · rw [h0,mul_zero,sub_zero,abs_nonpos_iff] at h
      rw [h0,h,zero_mul]
    · field_simp; ring
  have pq (i : ℕ) (p : Vec n) : (arithmetic F hu hg).den op i p = F.dot 1 i p (op i p) := by
    change dot p (op i p)+(F.dot 1 i p (op i p)-dot p (op i p)) = _
    ring
  have upd (x y z : Vec n) : add x (sub y x) = y := by ext; simp [add,sub]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Arithmetic.run,ih,Spir.stableCG]
    let x := Spir.stableCG F op c k
    have ha : (arithmetic F hu hg).alpha op k (st x) =
        F.quot 0 k (F.dot 0 k x.r x.r) (F.dot 1 k x.p (op k x.p)) := by
      unfold Arithmetic.alpha
      rw [rr,pq]
      exact rel_eq (F.quot_bound 0 k _ _)
    have hr : (arithmetic F hu hg).nextR op k (st x) = (Spir.stableStep F op k x).r := by
      unfold Arithmetic.nextR
      rw [ha]
      change add (sub x.r (smul _ (op k x.p))) (sub (F.update 1 k x.r _ (op k x.p))
        (add x.r (smul (-_) (op k x.p)))) = F.update 1 k x.r _ (op k x.p)
      ext i
      simp only [add,sub,smul]
      ring
    have hb : (arithmetic F hu hg).beta op k (st x) =
        F.quot 1 k (F.dot 0 (k+1) (Spir.stableStep F op k x).r (Spir.stableStep F op k x).r)
          (F.dot 0 k x.r x.r) := by
      unfold Arithmetic.beta
      rw [hr,rr,rr]
      exact rel_eq (F.quot_bound 1 k _ _)
    change (arithmetic F hu hg).advance op k (st x) = st (Spir.stableStep F op k x)
    unfold Arithmetic.advance
    rw [hr,ha,hb]
    unfold st
    congr 1
    · exact upd _ _ 0
    · exact upd _ _ 0

/-! ### Geometry and the four factors -/

lemma isometry {Q : Spir.Rect d n} (h : Qᵀ * Q = 1) (y : Vec n) : norm (Q *ᵥ y) = norm y := by
  have e : normSq (Q *ᵥ y) = normSq y := by
    rw [sq_dot,sq_dot]
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,h,one_mulVec]
  unfold norm
  rw [e]

lemma solve {T : Mat n} {p x : Vec n} (h : Spir.StableSolve T p x a u s) :
    norm (sub (T *ᵥ x) p) ≤ a*u*s*norm x := by
  obtain ⟨E,hp,he⟩ := h
  have e : sub (T *ᵥ x) p = smul (-1) (E *ᵥ x) := by
    rw [← hp,add_mulVec]
    ext i
    simp only [sub,smul,Pi.add_apply]
    ring
  rw [e,Proof.norm_smul]
  simpa using he x

lemma geometry {A : Spir.Rect m n} {S : Spir.Rect d m} {B : Spir.Rect d n} {R : Mat n}
    (hs : 0 < s) (hκ : 1 ≤ κ) (hu : 0 < u) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (hqr : Spir.StableQR B R q u s) (h : (b+q)*(κ*u) ≤ 1/500) : Geometry A R s κ := by
  obtain ⟨Q,hQ,hR⟩ := hqr
  refine ⟨hs,hκ,upper,lower,fun x => ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (lower x) (show 0 ≤ (b+q)*u by positivity)
  have h2 := mul_le_mul_of_nonneg_right h (Proof.norm_nonneg (A *ᵥ x))
  have p := norm_diff (Q *ᵥ R *ᵥ x) (B *ᵥ x)
  have r := norm_rev (Q *ᵥ R *ᵥ x) (B *ᵥ x)
  rw [isometry hQ] at p r
  constructor <;> linarith only [p,r,hR x,h1,h2,sketch x,(distortion x).1,(distortion x).2,
    norm_rev (B *ᵥ x) (S *ᵥ A *ᵥ x),norm_diff (B *ᵥ x) (S *ᵥ A *ᵥ x)]

lemma apply_error {A : Spir.Rect m n} {R : Mat n} {op : ℕ → Vec n → Vec n}
    (G : Geometry A R s κ) (hu : 0 < u) (ha : 0 ≤ a) (hs : 15774*a*(κ*u) ≤ 1)
    (h : Spir.StableApply A R a u s op) (i : ℕ) (p : Vec n) :
    norm (sub (op i p) (matVec (normal A R) p)) ≤ 15774*a*(κ*u)*norm p := by
  obtain ⟨x,y,z,h1,h2,h3,h4⟩ := h i p
  have pos (v : Vec n) : 0 ≤ a*u*s*norm v := by
    have := G.scale
    have := Proof.norm_nonneg v
    positivity
  have F : Four A R s u a a p x y z (op i p) :=
    ⟨by linarith only [solve h1,pos x],h2,h3,by linarith only [solve h4,pos (op i p)]⟩
  have e := four_error G F hu ha ha (by linarith only [hs])
  linarith only [e]

lemma price_bound (ha : 0 ≤ a) (hg : 1 ≤ g) (hκ : 1 ≤ κ) (hu : 0 < u) :
    2*price n (15774*a*(κ*u)) (g*u) u+4*u ≤ Spir.stableError n a g*(κ*u) := by
  have hud : u ≤ κ*u := by linarith only [mul_le_mul_of_nonneg_right hκ hu.le]
  have hgd : g*u ≤ g*(κ*u) := mul_le_mul_of_nonneg_left hud (by linarith)
  have hδ := hu.trans_le hud
  have hg0 : 0 ≤ g := by linarith
  have hk : 0 ≤ Spir.kernelFactor a g := by unfold Spir.kernelFactor; positivity
  have h : noise (15774*a*(κ*u)) (g*u) ≤ Spir.kernelFactor a g*(κ*u) := by
    unfold noise Spir.kernelFactor
    linarith only [hgd]
  have h₁ : 0 ≤ (height n:ℝ)^5*Spir.kernelFactor a g*(κ*u) := by positivity
  have h₂ : 0 ≤ (n:ℝ)*(κ*u) := by positivity
  change _ ≤ (8*(251*Spir.kernelFactor a g+65000*200000*(n:ℝ))+
    2*10^23*(height n:ℝ)^5*Spir.kernelFactor a g+4)*(κ*u)
  unfold price
  split
  next hN =>
    have hNr : (count (noise (15774*a*(κ*u)) (g*u)):ℝ) ≤ 200000*n := by exact_mod_cast hN
    unfold cost
    linarith only [h,hud,h₁,mul_le_mul hNr hud hu.le (by positivity)]
  next =>
    have ht : 15774*a*(κ*u)+g*u ≤ Spir.kernelFactor a g*(κ*u) := by
      unfold noise at h
      linarith only [h,mul_nonneg hg0 hu.le]
    linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg (height n)) 5),
      hud,h₂,mul_nonneg hk hδ.le]

theorem cg_inner_solver_stable {m n d : ℕ} (hn : 0 < n)
    {u s κ a b g q : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 1 ≤ g) (hq : 0 ≤ q)
    (A : Spir.Rect m n) (S : Spir.Rect d m) (B : Spir.Rect d n) (R : Mat n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (hqr : Spir.StableQR B R q u s)
    (small : Spir.stableSmall a b g q * (κ * u) ≤ 1)
    (op : ℕ → Vec n → Vec n) (apply : Spir.StableApply A R a u s op) (F : Spir.StableCG n g u)
    (c c' : Vec n) (input : norm (sub c' c) ≤ u * norm c) :
    let M := (R⁻¹)ᵀ * Aᵀ * A * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ Spir.stableLimit n a g κ u ∧
      (k = Spir.stableLimit n a g κ u ∨ (Spir.stableCG F op c' k).r = 0) ∧
      (∀ i < k, (Spir.stableCG F op c' i).r ≠ 0) ∧
      Spir.stableLimit n a g κ u ≤ Nat.ceil (5040 * Real.log (21 / u)) ∧
      (∀ i < k, F.dot 1 i (Spir.stableCG F op c' i).p (op i (Spir.stableCG F op c' i).p) ≠ 0 ∧
        F.dot 0 i (Spir.stableCG F op c' i).r (Spir.stableCG F op c' i).r ≠ 0) ∧
      norm (sub (Spir.stableCG F op c' k).x (M⁻¹ *ᵥ c)) ≤ Spir.stableError n a g * (κ * u) * norm c := by
  intro M
  have hκ0 : 0 < κ := by linarith
  have hud : u ≤ κ*u := by linarith only [mul_le_mul_of_nonneg_right hκ hu.le]
  have hδ := hu.trans_le hud
  have hg0 : 0 ≤ g := by linarith
  have hk : 0 ≤ Spir.kernelFactor a g*(κ*u) := by unfold Spir.kernelFactor; positivity
  have hbq : 0 ≤ (b+q)*(κ*u) := by positivity
  unfold Spir.stableSmall at small
  have small1 : Spir.kernelFactor a g*(κ*u) ≤ 1/50000000 := by linarith only [small,hbq]
  have small2 : (b+q)*(κ*u) ≤ 1/500 := by linarith only [small,hk]
  have hgd : g*u ≤ g*(κ*u) := mul_le_mul_of_nonneg_left hud hg0
  have hε : 0 ≤ 15774*a*(κ*u) := by positivity
  have hnoise : noise (15774*a*(κ*u)) (g*u) ≤ 1/50000000 := by
    unfold noise
    unfold Spir.kernelFactor at small1
    linarith only [small1,hgd]
  have hγ : u ≤ g*u := by linarith only [mul_le_mul_of_nonneg_right hg hu.le]
  have G := geometry hs hκ hu hb hq upper lower distortion sketch hqr small2
  have spec := G.spectrum
  have H : Model (normal A R) (15774*a*(κ*u)) (g*u) u := ⟨spec,hε,hu,hγ,hnoise⟩
  have hε1 : 15774*a*(κ*u) ≤ 1 := by
    unfold noise at hnoise
    linarith only [hnoise,mul_nonneg hg0 hu.le]
  let y := Minv spec.2.2.1 c
  let y' := Minv spec.2.2.1 c'
  have hy : matVec (normal A R) y = c := matVec_Minv spec c
  have hy' : matVec (normal A R) y' = c' := matVec_Minv spec c'
  obtain ⟨k,⟨stop,term,nz⟩,kl,kd,safe,err⟩ := LinearBudget.solve hn H (arithmetic F hu hg) op
    (apply_error G hu ha hε1 apply) c' y' hy'
  have hM : normal A R = M := by
    simp only [normal,pre,transpose_mul,M,Matrix.mul_assoc]
  have hdet : IsUnit M.det := by
    rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
    intro v v' h
    rw [← hM] at h
    have e := congrArg (Proof.Minv spec.2.2.1) h
    change Minv _ (matVec _ v) = Minv _ (matVec _ v') at e
    rwa [Minv_matVec spec,Minv_matVec spec] at e
  have sol : M⁻¹ *ᵥ c = y := by
    rw [← hy,hM]
    change M⁻¹ *ᵥ (M *ᵥ y) = y
    rw [mulVec_mulVec,nonsing_inv_mul M hdet,one_mulVec]
  simp only [cg_eq] at term nz err
  refine ⟨G.invertible,hdet,k,stop,term,nz,(horizon_bounds n hε hu hγ hnoise).1,?_,?_⟩
  · intro i hi
    have h := safe i hi
    rw [cg_eq] at h
    constructor
    · intro e
      apply h.1
      change dot _ _+(F.dot 1 i _ _-dot _ _) = 0
      rw [add_sub_cancel]; exact e
    · intro e
      apply h.2
      change normSq _*(1+rel (F.dot 0 i _ _) (normSq _)) = 0
      unfold rel
      split_ifs with h0
      · rw [show normSq (st (Spir.stableCG F op c' i)).r = 0 from h0,zero_mul]
      · rw [show F.dot 0 i (st (Spir.stableCG F op c' i)).r (st (Spir.stableCG F op c' i)).r = 0
          from e]; ring
  · rw [sol]
    have h1 : u ≤ 1 := by
      unfold noise at hnoise
      linarith only [hnoise,hγ,hε]
    have hc : norm c' ≤ 2*norm c := by
      linarith only [norm_diff c' c,input,mul_le_mul_of_nonneg_right h1 (Proof.norm_nonneg c)]
    have he : norm (sub y' y) ≤ 4*u*norm c := by
      have h := norm_Minv_le spec (matVec (normal A R) (sub y' y))
      rw [Minv_matVec spec,matVec_sub,hy',hy] at h
      linarith only [h,input]
    have hp := price_nn n hε hu hγ
    apply le_trans _ (mul_le_mul_of_nonneg_right (price_bound (n:=n) ha hg hκ hu)
      (Proof.norm_nonneg c))
    apply (triangle _ y' _).trans
    change norm (sub (st (Spir.stableCG F op c' k)).x y') + _ ≤ _
    linarith only [he,err,mul_le_mul_of_nonneg_left hc hp]

end IE43.Stable
