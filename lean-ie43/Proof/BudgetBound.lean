/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetPrefix

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

def count (l : ℝ) := Nat.ceil (1400*Real.log (21/l))

lemma logMajor {x : ℝ} (hx : 0 < x) (k : ℕ) (h : x ≤ 2^k) :
    Real.log x ≤ k := by
  apply (Real.log_le_log hx h).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])

lemma logpos {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/50000000) :
    0 ≤ Real.log (21/l) :=
  Real.log_nonneg ((le_div_iff₀ hl).mpr (by linarith))

lemma count_small {l : ℝ} (hl : 0 < l) (hu : l ≤ 1/50000000) :
    (count l:ℝ)*l ≤ 1/1000 := by
  have hc : (count l:ℝ) < 1400*Real.log (21/l)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg (by norm_num) (logpos hl hu))
  have hg := logMajor (show (0:ℝ) < 21*50000000 by norm_num) 30 (by norm_num)
  norm_num at hg
  have hb : Real.log (21/l) ≤ 30+1/(50000000*l) := by
    have e : 21/l = 21*50000000*(1/(50000000*l)) := by field_simp
    rw [e,Real.log_mul (by norm_num) (by positivity)]
    linarith only [hg,Real.log_le_sub_one_of_pos (show 0 < 1/(50000000*l) by positivity)]
  have he : 1/(50000000*l)*l = 1/50000000 := by field_simp
  linarith only [mul_le_mul_of_nonneg_right hb hl.le,mul_le_mul_of_nonneg_right hc.le hl.le,he,hu]

lemma count_log {l : ℝ} (hl : 0 < u) (h : u ≤ l) (hu : l ≤ 1/50000000) :
    count l ≤ logSteps u := by
  apply Nat.ceil_mono
  have hh := Real.log_le_log (show 0 < 21/l by
      have := hl.trans_le h
      positivity)
    (div_le_div_of_nonneg_left (by norm_num) hl h)
  linarith only [hh,logpos (hl.trans_le h) hu]

lemma count_or_small (hn : 0 < n) (he : 0 ≤ ε) (hg : 0 < γ)
    (hk : ¬ count (noise ε γ) ≤ 200000*n) : small n ε γ := by
  have hl : 0 < noise ε γ := by unfold noise; positivity
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  by_contra h
  unfold small at h
  push Not at h
  have h' : (1:ℝ) ≤ 10^24*(height n:ℝ)^2*noise ε γ := by
    unfold noise
    linarith only [h,mul_nonneg (sq_nonneg (height n:ℝ)) hg.le]
  have hH : (height n:ℝ) ≤ 31*n := by unfold height; push_cast; linarith
  have ha : 21/noise ε γ ≤ 2^111*(n:ℝ)^2 := by
    rw [div_le_iff₀ hl]
    have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hH 2) hl.le
    linarith only [h',ht,mul_nonneg (sq_nonneg (n:ℝ)) hl.le]
  have hb := Real.log_le_log (by positivity) ha
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hb
  push_cast at hb
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  apply hk
  unfold count
  rw [Nat.ceil_le]
  push_cast
  linarith only [h1,hb,h2,Real.log_le_sub_one_of_pos (show (0:ℝ) < n by positivity)]

lemma residual {l : ℝ} (hl : 0 < l) (spec : hasSpectralBounds M (1/4) 105)
    {r : Vec n} (h : Phi spec.2.2.1 r ≤ (1-1/700)^(count l)*Phi spec.2.2.1 c) :
    norm r ≤ l*norm c := by
  have hp : (1-1/700:ℝ)^(count l) ≤ (l/21)^2 := by
    calc
      _ ≤ Real.exp (-(1/700)) ^ (count l) := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith [Real.add_one_le_exp (-(1/700))]
      _ = Real.exp ((count l:ℝ)* -(1/700)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(2 * Real.log (21/l))) := by
        apply Real.exp_le_exp.mpr
        have h1 : 1400*Real.log (21/l) ≤ (count l:ℝ) := Nat.le_ceil _
        linarith only [h1]
      _ = _ := by
        rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
          Real.exp_log (by positivity),← inv_pow,inv_div]
  have h1 := (Phi_bounds spec r).1.trans (h.trans
    (mul_le_mul_of_nonneg_left (Phi_bounds spec c).2 (pow_nonneg (by norm_num) _)))
  refine le_of_sq_le_sq ?_ (mul_nonneg hl.le (Proof.norm_nonneg _))
  rw [mul_pow,norm_sq,norm_sq]
  have ha : 0 ≤ normSq c := by rw [← norm_sq]; positivity
  linarith only [h1, mul_le_mul_of_nonneg_right hp ha,mul_nonneg (sq_nonneg l) ha]

def cost (ε γ u : ℝ) (k : ℕ) : ℝ := 4*(251*noise ε γ+65000*k*u)

theorem linear_forward (tr : FPCGTrace M c ε γ u) (H : Model M ε γ u) {k : ℕ}
    (hk : k ≤ count (noise ε γ)) (term : k = count (noise ε γ) ∨ tr.r k = 0)
    (nz : ∀ i < k, tr.r i ≠ 0) (y : Vec n) (hy : matVec M y = c) :
    (∀ i < k, guards tr i) ∧ norm (sub (tr.x k) y) ≤ cost ε γ u k*norm c := by
  have hl := H.bounds.2.2.1
  have h := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hl.le).trans (count_small hl H.small)
  obtain ⟨p,g⟩ := induction_budget H h nz
  have hr : norm (tr.r k) ≤ noise ε γ * norm c := by
    rcases term with rfl|e
    · exact residual hl H.spec p.power
    · rw [(norm_eq_zero_iff _).mpr e]
      exact mul_nonneg hl.le (Proof.norm_nonneg _)
  have he : matVec M (sub (tr.x k) y) = sub (gap tr k) (tr.r k) := by
    rw [matVec_sub,hy]; ext; simp only [gap,sub]; ring
  have hm := norm_Minv_le H.spec (matVec M (sub (tr.x k) y))
  rw [Minv_matVec H.spec,he] at hm
  have hg := p.gapB
  refine ⟨g,?_⟩
  unfold control allowance at hg
  have hi : ε ≤ noise ε γ := by unfold noise; linarith only [H.bounds.1]
  unfold cost
  linarith only [hm,hr,hg,Proof.norm_sub_le (gap tr k) (tr.r k),
    mul_le_mul_of_nonneg_right hi (Proof.norm_nonneg c),
    mul_nonneg H.he (show 0 ≤ root H.spec.2.2.1 (tr.r k) from Real.sqrt_nonneg _)]
end IE43.LinearBudget
