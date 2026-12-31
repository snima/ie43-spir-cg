/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetDrift

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

variable {tr : FPCGTrace M c ε γ u} {i : ℕ}

lemma polarization (hs : hasSpectralBounds M (1/4) 105)
    (x y : Vec n) :
    Phi hs.2.2.1 y - Phi hs.2.2.1 x =
    dot (add y x) (Minv hs.2.2.1 (sub y x)) := by
  let h := hs.2.2.1
  have e : Minv h (sub y x) = sub (Minv h y) (Minv h x) := by
    have hh : matVec M (sub (Minv h y) (Minv h x)) = sub y x := by
      rw [matVec_sub,matVec_Minv hs,matVec_Minv hs]
    rw [← hh,Minv_matVec hs]
  rw [e,dot_sub_right,dot_add_left,dot_add_left]
  unfold Phi
  have hxy := dot_Minv_symm hs x y
  rw [dot_comm (Minv _ x) y] at hxy
  unfold h
  linarith only [hxy]

lemma phiScale (hs : isSymm M) (b : ℝ) (x : Vec n) :
    Phi hs (smul b x) = b^2 * Phi hs x := by
  rw [Phi,Minv_smul,dot_smul_left,dot_smul_right,Phi]; ring

lemma phinn (hs : hasSpectralBounds M (1/4) 105) (x : Vec n) : 0 ≤ Phi hs.2.2.1 x := by
  apply le_trans _ (Phi_bounds hs x).1
  rw [← norm_sq]; positivity

def root (hs : isSymm M) (x : Vec n) := Real.sqrt (Phi hs x)

lemma rootSq (hs : hasSpectralBounds M (1/4) 105) (x : Vec n) :
    root hs.2.2.1 x ^ 2 = Phi hs.2.2.1 x := Real.sq_sqrt (phinn hs x)

lemma rootUB (hs : hasSpectralBounds M (1/4) 105) (x : Vec n) :
    root hs.2.2.1 x ≤ 2*norm x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Proof.norm_nonneg _))
  rw [rootSq hs,mul_pow,norm_sq]
  linarith only [(Phi_bounds hs x).2]

namespace Step
variable (S : Step tr i)
include S
lemma dropUnit (hs : hasSpectralBounds M (1/4) 105) :
    Phi hs.2.2.1 (rr tr i) ≤ Phi hs.2.2.1 (rv tr i)-9/10*tr.alpha i := by
  let f := sub (drn tr i) (smul (tr.alpha i) (hh tr i))
  have hf : norm f ≤ 6*noise ε γ := by
    apply (Proof.norm_sub_le _ _).trans
    rw [Proof.norm_smul,abs_of_pos S.apos]
    unfold noise
    linarith only [S.dg,mul_le_mul_of_nonneg_left S.data.prod S.apos.le,
      mul_le_mul_of_nonneg_left S.sizeA.az S.model.he,S.model.bounds.1,S.model.he]
  have hr : norm (add (rr tr i) (rv tr i)) ≤ 29 := by
    apply (Proof.norm_add_le _ _).trans
    rw [tnorm tr i S.pos,S.data.unit]
    linarith only [S.tratio.2.1]
  have e : sub (rr tr i) (rv tr i) = add (smul (-tr.alpha i) (matVec M (pv tr i))) f := by
    rw [req,qeq]
    ext k
    simp only [f,sub,smul,add,mv]; ring
  have he := polarization hs (rv tr i) (rr tr i)
  rw [e,Minv_add,Minv_smul,Minv_matVec hs,dot_add_right,dot_smul_right,dot_add_left] at he
  have h := abs_dot_Minv_le hs (add (rr tr i) (rv tr i)) f
  have hf' : norm f ≤ 6*(1/50000000) := by linarith only [hf,S.model.small]
  have h' := mul_le_mul (mul_le_mul_of_nonneg_left hr (show (0:ℝ) ≤ 1/(1/4) by norm_num))
    hf' (Proof.norm_nonneg _) (by norm_num)
  have hlo : 98/100 ≤ dot (rr tr i) (pv tr i)+dot (rv tr i) (pv tr i) := by
    have b := S.xi
    unfold ortho at b
    linarith only [(abs_le.mp S.rzbound).1,(abs_le.mp b).1]
  linarith only [he,(abs_le.mp h).2,h',mul_le_mul_of_nonneg_left hlo S.apos.le,S.sizeA.lo]

lemma decrease (hs : hasSpectralBounds M (1/4) 105) :
    Phi hs.2.2.1 (tr.r (i+1)) ≤ Phi hs.2.2.1 (tr.r i)-9/10*tr.alpha i*(sn tr i)^2 := by
  have e := S.dropUnit hs
  rw [rr,rv,un,un,phiScale,phiScale,inv_pow] at e
  have h := mul_le_mul_of_nonneg_left e (sq_nonneg (sn tr i))
  rw [mul_sub,← mul_assoc,← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 S.pos.ne')] at h
  linarith only [h]

lemma contraction (hs : hasSpectralBounds M (1/4) 105) :
    Phi hs.2.2.1 (tr.r (i+1)) ≤ (1-1/700)*Phi hs.2.2.1 (tr.r i) := by
  have h := (Phi_bounds hs (tr.r i)).2
  rw [← norm_sq] at h
  change _ ≤ 1/(1/4)*(sn tr i)^2 at h
  linarith only [h,S.decrease hs,mul_le_mul_of_nonneg_right S.sizeA.lo (sq_nonneg (sn tr i)),
    sq_nonneg (sn tr i)]

lemma telescope (hs : hasSpectralBounds M (1/4) 105) :
    tr.alpha i*norm (tr.p i) ≤
      125*(root hs.2.2.1 (tr.r i)-root hs.2.2.1 (tr.r (i+1))) := by
  let x := root hs.2.2.1 (tr.r i)
  let y := root hs.2.2.1 (tr.r (i+1))
  have h : y^2 ≤ x^2-9/10*tr.alpha i*(sn tr i)^2 := by
    unfold x y; rw [rootSq hs,rootSq hs]; exact S.decrease hs
  have hxy : y ≤ x := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ x from Real.sqrt_nonneg _)
    linarith only [h,mul_nonneg S.apos.le (sq_nonneg (sn tr i))]
  have hl : x+y ≤ 4*sn tr i := by
    have h' : x ≤ 2*sn tr i := rootUB hs (tr.r i)
    linarith only [h',hxy]
  have ht : tr.alpha i * sn tr i ≤ 5*(x-y) := by
    apply le_of_mul_le_mul_right _ S.pos
    linarith only [h,mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hxy),
      mul_nonneg S.apos.le (sq_nonneg (sn tr i))]
  rw [normalized tr i S.pos (tr.p i),← mul_assoc]
  exact (mul_le_mul_of_nonneg_left S.data.zu (mul_nonneg S.apos.le S.pos.le)).trans
    (by change tr.alpha i * sn tr i * 25 ≤ 125*(x-y); linarith only [ht])
end Step
end IE43.LinearBudget
