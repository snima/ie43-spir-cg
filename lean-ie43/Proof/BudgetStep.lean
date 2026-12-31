/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetSize

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

variable (tr : FPCGTrace M c ε γ u) (i : ℕ)

structure Step : Prop where
  model : Model M ε γ u
  pos : 0 < sn tr i
  xi : |ortho tr i| ≤ 1/1000
  J : |cj tr i| ≤ 8
  data : Shape (rv tr i) (pv tr i) (mv tr i) (hh tr i) (qq tr i) ε
  guard : guards tr i
  alpha : |tr.alpha i*dot (pv tr i) (qq tr i)-1| ≤ 600*γ
  sizeA : Size (pv tr i) (qq tr i) (tr.alpha i)

lemma step (H : Model M ε γ u) (hp : 0 < sn tr i)
    (hx : |ortho tr i| ≤ 1/1000) (hj : |cj tr i| ≤ 8) : Step tr i := by
  have S := getShape tr i H hp hx hj
  obtain ⟨gd,da⟩ := curvature tr i H hp S
  exact ⟨H,hp,hx,hj,S,gd,da,size H S (qeq tr i) da⟩

lemma req : rr tr i = add (sub (rv tr i) (smul (tr.alpha i) (qq tr i))) (drn tr i) := by
  unfold rr rv qq drn un
  rw [tr.r_step]
  ext k
  simp only [add,smul,sub]; ring

lemma tnorm (hp : 0 < sn tr i) : norm (rr tr i) = ratio tr i := by
  rw [rr,un,Proof.norm_smul,abs_of_pos (inv_pos.mpr hp),ratio,div_eq_inv_mul]; rfl

lemma rte (hp : 0 < sn tr (i+1)) :
    rr tr i = smul (ratio tr i) (rv tr (i+1)) := by
  unfold rr ratio rv un
  ext j
  simp only [smul]
  rw [div_eq_mul_inv]; field_simp

namespace Step
variable {tr i} (S : Step tr i)
include S
lemma apos : 0 < tr.alpha i := by linarith only [S.sizeA.lo]
lemma dn : norm (drn tr i) ≤ 81*u := by
  have e := tr.dr_bound i
  have h := S.pos
  rw [abs_of_pos S.apos, normalized tr i h (tr.dr i),normalized tr i h (tr.q i)] at e
  change sn tr i*norm (drn tr i) ≤ 3*u*(sn tr i+tr.alpha i*(sn tr i*norm (qq tr i))) at e
  apply le_of_mul_le_mul_left _ h
  linarith only [e,mul_le_mul_of_nonneg_left S.sizeA.aq (mul_nonneg h.le S.model.hu.le)]
lemma dg : norm (drn tr i) ≤ 81*γ :=
  S.dn.trans (mul_le_mul_of_nonneg_left S.model.hg (by norm_num))

lemma tratio : 0 ≤ ratio tr i ∧ ratio tr i ≤ 28 ∧ ratio tr i*norm (pv tr i) ≤ 48 := by
  rw [← tnorm tr i S.pos]
  have e : norm (rr tr i) ≤ 1 + tr.alpha i*norm (qq tr i) + 81*γ := by
    rw [req]
    apply (Proof.norm_add_le _ _).trans
    apply add_le_add _ S.dg
    apply (Proof.norm_sub_le _ _).trans
    rw [S.data.unit,Proof.norm_smul,abs_of_pos S.apos]
  refine ⟨Proof.norm_nonneg _,by linarith only [e,S.sizeA.aq,S.model.bounds.2.1],?_⟩
  have hg := mul_le_mul S.model.bounds.2.1 S.data.zu (Proof.norm_nonneg _) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_right e (Proof.norm_nonneg (pv tr i)),hg,S.data.zu,S.sizeA.azq]

omit S in
lemma rz : dot (rr tr i) (pv tr i) = ortho tr i -
    (tr.alpha i*dot (pv tr i) (qq tr i)-1)+dot (drn tr i) (pv tr i) := by
  rw [req,dot_add_left,dot_sub_left,dot_smul_left,dot_comm (qq tr i),ortho]; ring
lemma rzbound : |dot (rr tr i) (pv tr i)| ≤ 1/100 := by
  rw [rz]
  exact (ab (sb S.xi S.alpha) (db S.dg S.data.zu)).trans (by linarith only [S.model.bounds.2.1])

lemma direction (hn : 0 < sn tr (i+1)) :
    pv tr (i+1) = add (add (rv tr (i+1))
      (smul (ratio tr i*(1+deltaBeta tr i)) (pv tr i))) (ev tr i) ∧
    norm (ev tr i) ≤ 150*γ := by
  have hp := S.pos
  have h := S.model
  have nz : tr.r (i+1) ≠ 0 := mt (norm_eq_zero_iff _).mpr hn.ne'
  have e := beta_eq_mul_one_add_deltaBeta tr i
    (by rw [← norm_sq]; exact pow_ne_zero _ hp.ne') nz
    (right_ne_zero_of_mul S.guard.2)
  rw [← norm_sq,← norm_sq] at e
  change tr.beta i = (sn tr (i+1)^2/sn tr i^2)*(1+deltaBeta tr i) at e
  constructor
  · unfold rv ev pv un ratio
    rw [tr.p_step i nz,e]
    ext k
    simp only [smul,add]
    field_simp
  · have eq : tr.beta i*sn tr i = sn tr (i+1)*(ratio tr i*(1+deltaBeta tr i)) := by
      rw [e,ratio]; field_simp
    have hg : |1+deltaBeta tr i| ≤ 101/100 :=
      (ab (show |(1:ℝ)| ≤ 1 by norm_num) (betaRound tr i h)).trans (by linarith [h.bounds.2.1])
    have hβ : |tr.beta i| * norm (tr.p i) ≤ 49*sn tr (i+1) := by
      have hh := congrArg abs eq
      rw [abs_mul,abs_mul,abs_mul,abs_of_pos hp,abs_of_pos hn,abs_of_nonneg S.tratio.1] at hh
      rw [normalized tr i hp (tr.p i),← mul_assoc,hh]
      change sn tr (i+1)*(ratio tr i* |1+deltaBeta tr i|)*norm (pv tr i) ≤ _
      have ht := mul_le_mul S.tratio.2.2 hg (abs_nonneg _) (by norm_num)
      linarith only [mul_le_mul_of_nonneg_left ht hn.le,hn]
    have hd := tr.dp_bound i nz
    rw [normalized tr (i+1) hn (tr.dp i)] at hd
    change sn tr (i+1)*norm (ev tr i) ≤ 3*u*(sn tr (i+1)+|tr.beta i| * norm (tr.p i)) at hd
    apply le_of_mul_le_mul_left _ hn
    linarith only [hd,mul_le_mul_of_nonneg_left hβ h.hu.le,mul_le_mul_of_nonneg_left h.hg hn.le]

lemma xiNext (hn : 0 < sn tr (i+1)) : |ortho tr (i+1)| ≤ |ortho tr i| + noise ε γ := by
  obtain ⟨hd,he⟩ := S.direction hn
  have hu := unit tr (i+1) hn
  have eq : ortho tr (i+1) = ortho tr i + (-(tr.alpha i*dot (pv tr i) (qq tr i)-1)
      + dot (drn tr i) (pv tr i) + deltaBeta tr i*dot (rr tr i) (pv tr i)
      + dot (rv tr (i+1)) (ev tr i)) := by
    have h := rz (tr:=tr) (i:=i)
    rw [rte tr i hn,dot_smul_left] at h
    rw [ortho,hd,dot_add_right,dot_add_right,dot_self,← norm_sq,hu,
      dot_smul_right,rte tr i hn,dot_smul_left]
    linear_combination h
  rw [eq]
  have ha := S.alpha
  rw [← abs_neg] at ha
  apply (ab (le_refl _) (ab (ab (ab ha (db S.dg S.data.zu))
    (mb (betaRound tr i S.model) S.rzbound)) (db hu.le he))).trans
  unfold noise
  linarith only [S.model.he,S.model.bounds.1]

end Step
end IE43.LinearBudget
