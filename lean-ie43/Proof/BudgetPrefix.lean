/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetEnergy

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

variable (tr : FPCGTrace M c ε γ u) (H : Model M ε γ u) {i : ℕ}

def control (i : ℕ) := norm (gap tr i) + 125*ε*root H.spec.2.2.1 (tr.r i)
def allowance (ε u : ℝ) (i : ℕ) := 250*ε+65000*i*u
structure Prefix (i : ℕ) : Prop where
  power : Phi H.spec.2.2.1 (tr.r i) ≤ (1-1/700)^i * Phi H.spec.2.2.1 c
  gapB : control tr H i ≤ allowance ε u i * norm c
  inv : tr.r i ≠ 0 → |ortho tr i| ≤ i*noise ε γ ∧ |cj tr i| ≤ 8000*i*noise ε γ

lemma initial : Prefix tr H 0 := by
  constructor
  · simp [tr.init_r]
  · have g : gap tr 0 = 0 := by
      unfold gap; rw [tr.init_x,tr.init_r]; ext i; simp [sub,matVec]
    rw [control,g,(norm_eq_zero_iff _).mpr rfl,tr.init_r,allowance,Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left (rootUB H.spec c) H.he]
  · intro hn
    have hp : 0 < sn tr 0 := norm_pos_of_ne_zero hn
    have eq : pv tr 0 = rv tr 0 := by unfold pv rv; rw [tr.init_p,tr.init_r]
    have e : sub (rv tr 0) (rv tr 0) = 0 := by ext; simp [sub]
    rw [ortho,cj,drift,eq,dot_self,← norm_sq,unit tr 0 hp,e]
    simp [dot]

variable {tr H}
lemma Prefix.rbound (p : Prefix tr H i) : norm (tr.r i) ≤ 21*norm c := by
  have hp := pow_le_one₀ (show (0:ℝ) ≤ 1-1/700 by norm_num) (by norm_num) (n:=i)
  have e := (Phi_bounds H.spec (tr.r i)).1.trans (p.power.trans
    ((mul_le_of_le_one_left (phinn H.spec c) hp).trans (Phi_bounds H.spec c).2))
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Proof.norm_nonneg _))
  rw [← norm_sq,← norm_sq] at e
  rw [mul_pow]
  linarith only [e,sq_nonneg (norm c)]

lemma Prefix.xbound (p : Prefix tr H i) (hi : i*noise ε γ ≤ 1/1000) :
    norm (tr.x i) ≤ 92*norm c := by
  have hu : (i:ℝ)*u ≤ 1/30000000 := by
    unfold noise at hi
    linarith only [hi,mul_le_mul_of_nonneg_left H.hg (Nat.cast_nonneg (α:=ℝ) i),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) H.he]
  have ha : allowance ε u i ≤ 1 := by unfold allowance; linarith only [hu,H.bounds.2.2.2]
  have hg : norm (gap tr i) ≤ norm c := by
    have h := p.gapB
    unfold control at h
    linarith only [h,mul_le_mul_of_nonneg_right ha (Proof.norm_nonneg c),
      mul_nonneg H.he (show 0 ≤ root H.spec.2.2.1 (tr.r i) from Real.sqrt_nonneg _)]
  have he : matVec M (tr.x i) = add (sub c (tr.r i)) (gap tr i) := by
    unfold gap; ext j; simp only [add,sub]; ring
  have hm := norm_Minv_le H.spec (matVec M (tr.x i))
  rw [Minv_matVec H.spec,he] at hm
  linarith only [hm,Proof.norm_add_le (sub c (tr.r i)) (gap tr i),
    Proof.norm_sub_le c (tr.r i),p.rbound,hg]

lemma Prefix.gapNext (p : Prefix tr H i) (hi : i*noise ε γ ≤ 1/1000) (S : Step tr i) :
    control tr H (i+1) ≤ allowance ε u (i+1) * norm c := by
  have hr : sn tr i ≤ 21*norm c := p.rbound
  have hd : norm (tr.dr i) ≤ 81*u*(21*norm c) := by
    rw [normalized tr i S.pos,mul_comm (81*u)]
    exact mul_le_mul hr S.dn (Proof.norm_nonneg _) (mul_nonneg (by norm_num) (Proof.norm_nonneg _))
  have hap : tr.alpha i*norm (tr.p i) ≤ 105*norm c := by
    rw [normalized tr i S.pos,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left S.sizeA.az S.pos.le).trans (by linarith only [hr])
  have hx : norm (tr.dx i) ≤ 591*u*norm c := by
    have h := tr.dx_bound i
    rw [abs_of_pos S.apos] at h
    linarith only [h,mul_le_mul_of_nonneg_left (add_le_add (p.xbound hi) hap) H.hu.le]
  have hq : norm (smul (tr.alpha i) (tr.dq i)) ≤
      125*ε*(root H.spec.2.2.1 (tr.r i)-root H.spec.2.2.1 (tr.r (i+1))) := by
    rw [Proof.norm_smul,abs_of_pos S.apos]
    linarith only [mul_le_mul_of_nonneg_left (tr.dq_bound i) S.apos.le,
      mul_le_mul_of_nonneg_left (S.telescope H.spec) H.he]
  have g : gap tr (i+1) = add (add (sub (gap tr i) (smul (tr.alpha i) (tr.dq i)))
      (matVec M (tr.dx i))) (tr.dr i) := gap_step_identity tr i
  have h := p.gapB
  unfold control allowance at h ⊢
  rw [g]
  push_cast
  have ht := Proof.norm_add_le (add (sub (gap tr i) (smul (tr.alpha i) (tr.dq i)))
      (matVec M (tr.dx i))) (tr.dr i)
  linarith only [h,hx,hq,hd,ht,norm_matVec_le H.spec (tr.dx i),
    Proof.norm_add_le (sub (gap tr i) (smul (tr.alpha i) (tr.dq i))) (matVec M (tr.dx i)),
    Proof.norm_sub_le (gap tr i) (smul (tr.alpha i) (tr.dq i)),mul_nonneg H.hu.le (Proof.norm_nonneg c)]

lemma Prefix.localStep (p : Prefix tr H i) (hi : i*noise ε γ ≤ 1/1000) (hn : tr.r i ≠ 0) :
    Step tr i := by
  obtain ⟨hx,hj⟩ := p.inv hn
  exact step tr i H (norm_pos_of_ne_zero hn) (hx.trans hi) (hj.trans (by linarith only [hi]))

lemma Prefix.next (p : Prefix tr H i) (hi : i*noise ε γ ≤ 1/1000) (hn : tr.r i ≠ 0) :
    Prefix tr H (i+1) := by
  have S := p.localStep hi hn
  constructor
  · rw [pow_succ',mul_assoc]
    exact (S.contraction H.spec).trans (mul_le_mul_of_nonneg_left p.power (by norm_num))
  · exact p.gapNext hi S
  · intro hn'
    have hp : 0 < sn tr (i+1) := norm_pos_of_ne_zero hn'
    obtain ⟨hx,hj⟩ := p.inv hn
    push_cast
    constructor
    · linarith only [hx,S.xiNext hp]
    · linarith only [hj,S.nextDrift hp]

theorem induction_budget (H : Model M ε γ u) {k : ℕ}
    (hk : k*noise ε γ ≤ 1/1000) (nz : ∀ i < k, tr.r i ≠ 0) :
    Prefix tr H k ∧ ∀ i < k, guards tr i := by
  induction k with
  | zero => exact ⟨initial tr H,by simp⟩
  | succ k ih =>
    have h : k*noise ε γ ≤ 1/1000 := by
      push_cast at hk
      linarith only [hk,H.bounds.2.2.1]
    obtain ⟨p,g⟩ := ih h (fun i hi => nz i (by omega))
    have hn := nz k (Nat.lt_succ_self _)
    refine ⟨p.next h hn,?_⟩
    intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact g i lt
    · subst i; exact (p.localStep h hn).guard
end IE43.LinearBudget
