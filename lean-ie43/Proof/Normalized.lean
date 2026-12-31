/- Authors: Nima Sahraneshinsamani -/
import Proof.Tridiagonal

noncomputable section
namespace IE43.Cutoff
open Proof
set_option maxHeartbeats 2000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

structure Run (tr : FPCGTrace M c ε γ u) : Prop where
  spec : hasSpectralBounds M (1/4) 105
  he : 0 ≤ ε
  hu : 0 < u
  hg : u ≤ γ
  smallness : small n ε γ
  nz : ∀ i ≤ 30*n, tr.r i ≠ 0

def sn (tr : FPCGTrace M c ε γ u) (i : ℕ) := norm (tr.r i)
def ratio (tr : FPCGTrace M c ε γ u) (i : ℕ) := sn tr (i+1)/sn tr i
def wt (tr : FPCGTrace M c ε γ u) (i : ℕ) := (tr.alpha i)⁻¹
def un (tr : FPCGTrace M c ε γ u) (i : ℕ) (x : Vec n) := smul (sn tr i)⁻¹ x
def rv (tr : FPCGTrace M c ε γ u) (i : ℕ) := un tr i (tr.r i)
def pv (tr : FPCGTrace M c ε γ u) (i : ℕ) := un tr i (tr.p i)
def mv (tr : FPCGTrace M c ε γ u) (i : ℕ) := matVec M (pv tr i)
def ev (tr : FPCGTrace M c ε γ u) (i : ℕ) := un tr (i+1) (tr.dp i)
def fv (tr : FPCGTrace M c ε γ u) (i : ℕ) :=
  sub (mv tr i) (smul (wt tr i) (sub (rv tr i) (smul (ratio tr i) (rv tr (i+1)))))

namespace Run
variable {tr : FPCGTrace M c ε γ u} (R : Run tr) {i : ℕ}
include R
lemma pos (hi : i ≤ 30*n) : 0 < sn tr i := norm_pos_of_ne_zero (R.nz i hi)
lemma large : ε+γ ≤ scaleErr n (ε+γ) := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (height_one n) (n := 2))
    (add_nonneg R.he (R.hu.le.trans R.hg))
  simpa [scaleErr] using h
lemma nn : 0 ≤ scaleErr n (ε+γ) := (add_nonneg R.he (R.hu.le.trans R.hg)).trans R.large
lemma tiny : scaleErr n (ε+γ) ≤ 1/10^24 := R.smallness

lemma inv (hi : i ≤ 30*n) : StepInv R.spec tr i := by
  obtain ⟨a,b,d⟩ := sufficient R.he (R.hu.le.trans R.hg) R.smallness
  induction i using Nat.strong_induction_on with
  | h i ih =>
    cases i with
    | zero => exact stepInv_zero R.spec tr
    | succ k =>
      exact stepInv_succ R.spec tr R.he R.hu R.hg (budget n) a b d
        (by unfold budget height; omega : k+1 ≤ budget n)
        (fun j hj => R.nz j (by omega)) (fun j hj => ih j (by omega) (by omega))

lemma un_le (hi : i ≤ 30*n) (x : Vec n) (b : ℝ) (h : norm x ≤ b*sn tr i) :
    norm (un tr i x) ≤ b := by
  have hp := R.pos hi
  rw [un,Proof.norm_smul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_comm]
  exact h

lemma unit (hi : i ≤ 30*n) : norm (rv tr i) = 1 := by
  have hp := R.pos hi
  rw [rv,un,Proof.norm_smul,abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

lemma pbound (hi : i ≤ 30*n) : norm (tr.p i) ≤ 30*sn tr i := by
  have h := (p_norm_bounds R.spec tr (R.inv hi)).2
  rw [← norm_sq] at h
  have hp := R.pos hi
  apply le_of_sq_le_sq _ (by positivity)
  unfold sn
  linarith only [h,sq_nonneg (norm (tr.r i))]
lemma zbound (hi : i ≤ 30*n) : norm (pv tr i) ≤ 30 := R.un_le hi _ _ (R.pbound hi)
lemma wbound (hi : i ≤ 30*n) : norm (mv tr i) ≤ 3150 :=
  (norm_matVec_le R.spec _).trans (by linarith [R.zbound hi])

lemma step (hi : i < 30*n) :
    0 < wt tr i ∧ wt tr i ≤ 315 ∧ 0 ≤ ratio tr i ∧ ratio tr i ≤ 21 ∧
    |deltaBeta tr i| ≤ 4*scaleErr n (ε+γ) ∧
    norm (ev tr i) ≤ 4000*scaleErr n (ε+γ) ∧
    norm (un tr i (tr.dr i)) ≤ 150000*scaleErr n (ε+γ) ∧
    norm (un tr i (tr.dq i)) ≤ 30*scaleErr n (ε+γ) := by
  obtain ⟨a,b,d⟩ := sufficient R.he (R.hu.le.trans R.hg) R.smallness
  have hj : i+1 ≤ budget n := by unfold budget height; omega
  have hA := lemmaA_bounds R.spec tr R.he R.hu R.hg _ a b d (R.nz i hi.le) (R.inv hi.le)
  have hE := lemmaE_contraction R.spec tr R.he R.hu R.hg _ a b d (R.nz i hi.le) (R.inv hi.le)
  have hB := lemmaB_xi_bound R.spec tr R.he R.hu R.hg _ a b d hj (R.nz i hi.le)
    (R.nz (i+1) hi) (R.inv hi.le)
  have hδ := (deltaBeta_bounds R.spec tr R.hu R.hg _ a d i).2.1
  have ha : 0 < tr.alpha i := by linarith [hA.2.2.2.2.1]
  have hp := R.pos hi.le
  have hq := R.pos hi
  have hu : u ≤ scaleErr n (ε+γ) := by linarith [R.he,R.hg,R.large]
  have hγ : 0 < γ := R.hu.trans_le R.hg
  have hu' := R.hu
  refine ⟨inv_pos.mpr ha,?_,div_nonneg hq.le hp.le,?_,by linarith [R.large,R.he],?_,?_,?_⟩
  · rw [wt,inv_le_iff_one_le_mul₀ ha]; linarith [hA.2.2.2.2.1]
  · rw [ratio,div_le_iff₀ hp]
    exact hE.2.1.trans (mul_le_mul_of_nonneg_right
      (by apply Real.sqrt_le_iff.mpr; norm_num) hp.le)
  · apply R.un_le hi
    exact hB.2.2.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
  · apply R.un_le hi.le
    have hl : Real.sqrt (2*(105/(1/4))) ≤ 29 := by rw [Real.sqrt_le_iff]; norm_num
    apply hE.2.2.trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    linarith only [hu,hu',mul_le_mul_of_nonneg_right hl hu'.le]
  · apply R.un_le hi.le
    apply (tr.dq_bound i).trans
    apply (mul_le_mul_of_nonneg_left (R.pbound hi.le) R.he).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [R.large]) hp.le

lemma psi_bound (hi : i < 30*n) :
    |ratio tr i * dot (pv tr (i+1)) (mv tr i)| ≤ 10^13*scaleErr n (ε+γ) := by
  have hp := (R.pos hi.le).ne'
  have hq := (R.pos hi).ne'
  have e : ratio tr i * dot (pv tr (i+1)) (mv tr i) = psi tr (i+1) := by
    rw [mv,pv,pv,un,un,matVec_smul,dot_smul_left,dot_smul_right,ratio]
    simp only [psi,Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,← norm_sq]
    change _ = _ / (sn tr i)^2
    field_simp
  rw [e]
  apply (R.inv hi).psi_le.trans
  have hk : ((i+1:ℕ):ℝ) ≤ height n := by exact_mod_cast (show i+1 ≤ height n by unfold height; omega)
  have hl : ((i+1+1:ℕ):ℝ) ≤ height n := by exact_mod_cast (show i+1+1 ≤ height n by unfold height; omega)
  have hγ := R.hu.le.trans R.hg
  have h₁ := mul_le_mul_of_nonneg_right
    (hk.trans (show (height n:ℝ) ≤ (height n:ℝ)^2 by nlinarith [height_one n])) R.he
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul hk hl (by positivity) (by positivity)) hγ
  unfold scaleErr
  linarith only [h₁,h₂,mul_nonneg (sq_nonneg (height n:ℝ)) R.he,
    mul_nonneg (sq_nonneg (height n:ℝ)) hγ]

lemma direction (hi : i < 30*n) :
    rv tr (i+1) = sub (sub (pv tr (i+1))
      (smul (ratio tr i*(1+deltaBeta tr i)) (pv tr i))) (ev tr i) := by
  obtain ⟨a,_,d⟩ := sufficient R.he (R.hu.le.trans R.hg) R.smallness
  have hp := (R.pos hi.le).ne'
  have hq := (R.pos hi).ne'
  have he := beta_eq_mul_one_add_deltaBeta tr i
    (by rw [← norm_sq]; exact pow_ne_zero _ hp) (R.nz _ hi)
    (deltaBeta_bounds R.spec tr R.hu R.hg _ a d i).1
  rw [← norm_sq,← norm_sq] at he
  change tr.beta i = (sn tr (i+1)^2/sn tr i^2)*(1+deltaBeta tr i) at he
  unfold rv ev pv un ratio
  rw [tr.p_step i (R.nz _ hi),he]
  ext k
  simp only [smul,sub,add]
  field_simp
  ring

lemma first (hi : i < 30*n) : norm (fv tr i) ≤ 10^9*scaleErr n (ε+γ) := by
  obtain ⟨hd,hu,_,_,_,_,hr,hq⟩ := R.step hi
  have hp := (R.pos hi.le).ne'
  have hs := (R.pos hi).ne'
  have ha : tr.alpha i ≠ 0 := by intro h; simp [wt,h] at hd
  have eq : fv tr i = sub (smul (wt tr i) (un tr i (tr.dr i))) (un tr i (tr.dq i)) := by
    unfold fv mv pv rv un wt ratio
    rw [matVec_smul,tr.r_step i,tr.q_def i]
    ext k
    simp only [smul,sub,add]
    field_simp
    ring
  rw [eq]
  apply (Proof.norm_sub_le _ _).trans
  rw [Proof.norm_smul,abs_of_pos hd]
  linarith only [mul_le_mul hu hr (Proof.norm_nonneg _) (by norm_num),hq,R.nn]

lemma second (hi : i < 30*n) :
    norm (sub (matVec M (rv tr (i+1))) (sub (mv tr (i+1)) (smul (ratio tr i) (mv tr i)))) ≤
      10^9*scaleErr n (ε+γ) := by
  obtain ⟨_,_,ht,hu,hb,he,_,_⟩ := R.step hi
  have eq : sub (matVec M (rv tr (i+1))) (sub (mv tr (i+1)) (smul (ratio tr i) (mv tr i))) =
      sub (smul (-(ratio tr i*deltaBeta tr i)) (mv tr i)) (matVec M (ev tr i)) := by
    rw [R.direction hi,matVec_sub,matVec_sub,matVec_smul]
    ext k
    simp only [sub,smul,mv]
    ring
  rw [eq]
  apply (Proof.norm_sub_le _ _).trans
  rw [Proof.norm_smul,abs_neg,abs_mul,abs_of_nonneg ht]
  have hw := mul_le_mul (mul_le_mul hu hb (abs_nonneg _) (by norm_num))
    (R.wbound hi.le) (Proof.norm_nonneg _) (by have := R.nn; positivity)
  have hm := (norm_matVec_le R.spec _).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  linarith only [hw,hm,R.nn]

lemma work (hi : i < 30*n) :
    |dot (pv tr i) (mv tr i) - wt tr i| ≤ 10^6 * scaleErr n (ε+γ) := by
  obtain ⟨a,b,d⟩ := sufficient R.he (R.hu.le.trans R.hg) R.smallness
  obtain ⟨hpq,hσ,hδ,_,hl,_⟩ := lemmaA_bounds R.spec tr R.he R.hu R.hg _ a b d
    (R.nz i hi.le) (R.inv hi.le)
  obtain ⟨hd,hu,_,_,_,_,_,hq⟩ := R.step hi
  have ha : 0 < tr.alpha i := by linarith
  have hp := (R.pos hi.le).ne'
  have e : tr.alpha i * dot (tr.p i) (tr.q i) = sn tr i^2 * (1+deltaAlpha tr i) := by
    rw [alpha_eq_mul_one_add_deltaAlpha tr i hpq.ne' hσ,sn,norm_sq]
    field_simp
  have eq : dot (pv tr i) (mv tr i) - wt tr i =
      wt tr i*deltaAlpha tr i - dot (pv tr i) (un tr i (tr.dq i)) := by
    rw [tr.q_def i,dot_add_right] at e
    unfold mv pv wt un
    rw [matVec_smul,dot_smul_left,dot_smul_right,dot_smul_left,dot_smul_right]
    field_simp
    linarith only [e]
  rw [eq]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_pos hd]
  have h₁ := mul_le_mul hu hδ (abs_nonneg _) (by norm_num)
  have h₂ := (abs_dot_le _ _).trans (mul_le_mul (R.zbound hi.le) hq
    (Proof.norm_nonneg _) (by norm_num))
  linarith only [h₁,h₂,R.large,R.nn,R.he]

omit R in
private lemma product {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x*y| ≤ a*b :=
  (abs_mul x y).trans_le (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h))

lemma adjacent (hi : i < 30*n) :
    |wt tr i*ratio tr i*dot (rv tr i) (rv tr (i+1))| ≤ 10^17*scaleErr n (ε+γ) := by
  obtain ⟨_,_,ht,hu,hb,he,_,_⟩ := R.step hi
  have ht' : |ratio tr i| ≤ 21 := by rwa [abs_of_nonneg ht]
  have ht2 : |ratio tr i^2| ≤ 21*21 := by rw [sq]; exact product ht' ht'
  have hv := R.unit hi
  have heq : dot (rv tr (i+1)) (rv tr (i+1)) = 1 := by rw [dot_self,← norm_sq,hv]; norm_num
  have hh : dot (fv tr i) (rv tr (i+1)) =
      dot (rv tr (i+1)) (mv tr i) -
      wt tr i*(dot (rv tr i) (rv tr (i+1))-ratio tr i) := by
    rw [fv,dot_sub_left,dot_smul_left,dot_sub_left,dot_smul_left,heq,
      dot_comm (mv tr i),mul_one]
  conv_rhs at hh => lhs; rw [R.direction hi,dot_sub_left,dot_sub_left,dot_smul_left]
  have h1 := R.psi_bound hi
  have h2 := product ht2 (R.work hi)
  have h3 := product (product ht2 hb) ((abs_dot_le _ _).trans
    (mul_le_mul (R.zbound hi.le) (R.wbound hi.le) (Proof.norm_nonneg _) (by norm_num)))
  have h4 := product ht' ((abs_dot_le _ _).trans
    (mul_le_mul he (R.wbound hi.le) (Proof.norm_nonneg _) (by have := R.nn; positivity)))
  have h5 := product ht' ((abs_dot_le _ _).trans
    (mul_le_mul (R.first hi) hv.le (Proof.norm_nonneg _) (by have := R.nn; positivity)))
  have eq := congrArg (fun x : ℝ => ratio tr i*x) hh
  rw [abs_le]
  constructor <;> linarith only [eq,(abs_le.mp h1).1,(abs_le.mp h1).2,
    (abs_le.mp h2).1,(abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,
    (abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,R.nn]

lemma terminal (hi : i < 30*n) : -1 ≤ dot (rv tr (i+1)) (mv tr (i+1)) := by
  obtain ⟨_,_,_,_,hb,he,_,_⟩ := R.step hi
  have hδ : |1+deltaBeta tr i| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,R.tiny]
  have hw := (abs_dot_le _ _).trans
    (mul_le_mul he (R.wbound hi) (Proof.norm_nonneg _) (by have := R.nn; positivity))
  have hs : dot (pv tr i) (mv tr (i+1)) = dot (pv tr (i+1)) (mv tr i) := by
    rw [mv,dot_matVec_symm R.spec.2.2.1,dot_comm]; rfl
  have h₀ : 0 ≤ dot (pv tr (i+1)) (mv tr (i+1)) := by
    apply le_trans _ (R.spec.2.2.2 _).1
    rw [← norm_sq]; positivity
  rw [R.direction hi,dot_sub_left,dot_sub_left,dot_smul_left,hs]
  linarith only [h₀,(abs_le.mp hw).2,(abs_le.mp (product hδ (R.psi_bound hi))).2,R.tiny]

def stencilData (hn : 0 < n) : StencilData M tr.r (ε+γ) := by
  refine ⟨wt tr,ratio tr,rv tr,mv tr,fun _ hi => R.pos hi,fun _ _ => rfl,?_,
    fun _ hi => R.unit hi,?_,fun _ hi => R.first hi,fun _ hi => R.second hi,
    fun _ hi => R.adjacent hi,?_⟩
  · intro j hj
    have h := R.step hj
    exact ⟨h.1.le,h.2.2.1,h.2.2.2.1⟩
  · simp [mv,pv,rv,tr.init_p,tr.init_r]
  · have h := R.terminal (i := 30*n-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h
    exact h
end Run

/-- Ordinary CG with a precision-independent dimension cutoff. -/
theorem ordinary_cg (hn : 0 < n) (spec : hasSpectralBounds M (1/4) 105)
    (tr : FPCGTrace M c ε γ u) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : small n ε γ) {k : ℕ} (hk : k ≤ stop n u)
    (term : k = stop n u ∨ tr.r k = 0) (nz : ∀ i < k, tr.r i ≠ 0)
    (y : Vec n) (hy : matVec M y = c) :
    norm (sub (tr.x k) y) ≤ 10^23*(height n:ℝ)^5*(ε+γ)*norm c := by
  apply cutoff_forward hn spec tr he hu hg hs hk term nz _ y hy
  intro eq hz
  subst eq
  have R : Run tr := ⟨spec,he,hu,hg,hs,fun i hi =>
    (lt_or_eq_of_le hi).elim (nz i) (fun h => h.symm ▸ hz)⟩
  have ht := add_nonneg he (hu.le.trans hg)
  exact ⟨((R.stencilData hn).localData spec ht hs).witness spec ht (R.nz 0 (Nat.zero_le _))⟩

end IE43.Cutoff
