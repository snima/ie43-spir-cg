/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Proof.StepIdentities

/-!
# Acyclic Induction & Norm Bounds for IE-43

Proves Lemmas A, E, B, C, D, the iterate-norm bootstrap, and the full induction
`StepInv j → StepInv (j + 1)` along with the geometric series bound.
-/

namespace IE43.Proof

open IE43

section Helpers

/-- Dimensionless local orthogonality defect `ξ_j`. -/
noncomputable def xi {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : ℝ :=
  (dot (tr.r j) (tr.p j) - normSq (tr.r j)) / normSq (tr.r j)

/-- Normalized local `M`-conjugacy defect `ψ_j`. -/
noncomputable def psi {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : ℝ :=
  if j = 0 then 0 else dot (tr.p j) (matVec M (tr.p (j - 1))) / normSq (tr.r (j - 1))

/-- Residual gap `g_j = r_j - (c - M x_j)`. -/
def gap {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : Vec n :=
  sub (tr.r j) (sub c (matVec M (tr.x j)))

/-- `(1 + a)^m ≤ 1 + 2 * m * a` for `0 ≤ a` and `m * a ≤ 1/2`. -/
lemma pow_one_add_le (m : ℕ) (a : ℝ) (ha : 0 ≤ a) (hma : (m : ℝ) * a ≤ 1 / 2) :
    (1 + a) ^ m ≤ 1 + 2 * (m : ℝ) * a := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm_le : (m : ℝ) * a ≤ 1 / 2 := by
      have : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      nlinarith only [this, ha, hma]
    have hih := ih hm_le
    have ha1 : 0 ≤ 1 + a := by linarith
    have hstep : (1 + a) ^ (m + 1) ≤ (1 + 2 * (m : ℝ) * a) * (1 + a) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right hih ha1
    have hquad : (1 + 2 * (m : ℝ) * a) * (1 + a) ≤ 1 + 2 * ((m + 1 : ℕ) : ℝ) * a := by
      push_cast
      nlinarith only [hm_le, ha]
    exact le_trans hstep hquad

/-- Lower bound on `k_star`: `1 ≤ 12 K ln(2K / tilde_eps)` and `8 K ≤ 12 K ln(2K / tilde_eps)`. -/
lemma k_star_lower_bound (K tilde_eps : ℝ) (hK : 1 ≤ K) (ht_pos : 0 < tilde_eps) (ht_lt : tilde_eps ≤ 1) :
    1 ≤ 12 * K * Real.log (2 * K / tilde_eps) ∧
    8 * K ≤ 12 * K * Real.log (2 * K / tilde_eps) := by
  have h2 : (2 : ℝ) ≤ 2 * K / tilde_eps := by
    rw [le_div_iff₀ ht_pos]
    nlinarith
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    have h1 : (14 / 15 : ℝ) < Real.exp (-(1 / 15 : ℝ)) := by
      linarith only [Real.add_one_lt_exp (show (-(1 / 15 : ℝ)) ≠ 0 by norm_num)]
    have h2_exp : Real.exp (1 / 15 : ℝ) < 15 / 14 := by
      rw [Real.exp_neg, inv_eq_one_div] at h1
      have hpos : 0 < Real.exp (1 / 15 : ℝ) := Real.exp_pos _
      rw [lt_div_iff₀ hpos] at h1
      linarith only [h1]
    have h10 : Real.exp (2 / 3 : ℝ) < 2 := by
      have hexp10 : Real.exp (2 / 3 : ℝ) = (Real.exp (1 / 15 : ℝ)) ^ 10 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [hexp10]
      have hpow : (Real.exp (1 / 15 : ℝ)) ^ 10 < (15 / 14 : ℝ) ^ 10 :=
        pow_lt_pow_left₀ h2_exp (le_of_lt (Real.exp_pos _)) (by norm_num)
      have hnum : (15 / 14 : ℝ) ^ 10 < 2 := by norm_num
      linarith only [hpow, hnum]
    have hlog_lt := Real.log_lt_log (Real.exp_pos (2 / 3)) h10
    rwa [Real.log_exp] at hlog_lt
  have hlog : (2 / 3 : ℝ) < Real.log (2 * K / tilde_eps) :=
    lt_of_lt_of_le hlog2 (Real.log_le_log (by norm_num) h2)
  constructor <;> nlinarith

/-- Geometric series bound: `∑_{j < t} (√(1 - 1/(6K)))^j ≤ 12 * K`. -/
lemma geom_half_sum_le (K : ℝ) (hK : 1 ≤ K) (t : ℕ) :
    ∑ j ∈ Finset.range t, (Real.sqrt (1 - 1 / (6 * K))) ^ j ≤ 12 * K := by
  set q := Real.sqrt (1 - 1 / (6 * K))
  have hγ_pos : 0 < 1 / (6 * K) := by positivity
  have hγ_lt : 1 / (6 * K) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
  have hq_le : q ≤ 1 - 1 / (12 * K) := by
    rw [Real.sqrt_le_iff]
    constructor
    · have h12K_le : 1 / (12 * K) ≤ 1 / 12 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
      linarith only [h12K_le]
    · have h12K : (1 - 1 / (12 * K)) ^ 2 = 1 - 1 / (6 * K) + (1 / (12 * K)) ^ 2 := by ring
      nlinarith only [h12K, sq_nonneg (1 / (12 * K))]
  have hq_lt1 : q < 1 := by
    have h12K : 0 < 1 / (12 * K) := by positivity
    linarith only [hq_le, h12K]
  have hsum : ∑ j ∈ Finset.range t, q ^ j ≤ 1 / (1 - q) := by
    rw [geom_sum_eq (ne_of_lt hq_lt1)]
    have h1q : 0 < 1 - q := by linarith only [hq_lt1]
    have hqt : 0 ≤ q ^ t := pow_nonneg hq_nn t
    have hrewrite : (q ^ t - 1) / (q - 1) = (1 - q ^ t) / (1 - q) := by
      rw [← neg_div_neg_eq]; ring_nf
    rw [hrewrite, div_le_div_iff₀ h1q h1q]
    nlinarith only [hqt, h1q]
  have h1q_lb : 1 / (12 * K) ≤ 1 - q := by linarith only [hq_le]
  have hinv : 1 / (1 - q) ≤ 12 * K := by
    rw [div_le_iff₀ (by linarith only [hq_lt1])]
    have h1 : (1 / (12 * K)) * (12 * K) = 1 := by
      have hK0 : 12 * K ≠ 0 := by positivity
      field_simp [hK0]
    nlinarith only [h1, h1q_lb, hK]
  exact le_trans hsum hinv

end Helpers

section InductionStructure

/-- Full acyclic induction invariant at step `j`. -/
structure StepInv {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : Prop where
  xi_le : |xi tr j| ≤ 40 * (j : ℝ) * (L / μ) ^ 2 * gamma_n
  xi_eighth : |xi tr j| ≤ 1 / 8
  psi_le : |psi tr j| ≤
    7 * (j : ℝ) * (L / μ) ^ 2 * eps +
    300 * (j : ℝ) * ((j + 1 : ℕ) : ℝ) * L * (L / μ) ^ 3 * gamma_n
  psi_quarter : |psi tr j| ≤ L / 4
  pM_le : dot (tr.p j) (matVec M (tr.p j)) ≤ 2 * L * normSq (tr.r j)
  phi_le : Phi hSpec.2.2.1 (tr.r j) ≤ (1 - 1 / (6 * (L / μ))) ^ j * Phi hSpec.2.2.1 c
  gap_sum_le : norm (gap tr j) ≤
    ((2 * Real.sqrt 2 * (L / μ) / μ * eps + 19 * (L / μ) ^ 2 * u) *
      (∑ i ∈ Finset.range j, (Real.sqrt (1 - 1 / (6 * (L / μ)))) ^ i) +
      9 * (j : ℝ) * (L / μ) * u) * norm c
  gap_half : norm (gap tr j) ≤ (1 / 2) * norm c

lemma stepInv_zero {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u) :
    StepInv hSpec tr 0 := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  have hK : 0 ≤ L / μ := div_nonneg (le_of_lt hL) (le_of_lt hμ)
  have hxi0 : xi tr 0 = 0 := by
    unfold xi
    rw [tr.init_r, tr.init_p, dot_self, sub_self, zero_div]
  have hpsi0 : psi tr 0 = 0 := by unfold psi; simp
  have hg0 : gap tr 0 = 0 := by
    unfold gap
    rw [tr.init_r, tr.init_x]
    ext i; unfold sub matVec; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxi0, abs_zero]; simp
  · rw [hxi0, abs_zero]; norm_num
  · rw [hpsi0, abs_zero]
    simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero, le_refl]
  · rw [hpsi0, abs_zero]; linarith
  · rw [tr.init_p, tr.init_r]
    have hM := (hSpec.2.2.2 c).2
    have hL_nn : 0 ≤ L := le_of_lt hL
    nlinarith only [hM, hL_nn, normSq_nonneg c]
  · rw [tr.init_r, pow_zero, one_mul]
  · rw [hg0, (norm_eq_zero_iff 0).mpr rfl]
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, Nat.cast_zero, add_zero, zero_mul, le_refl]
  · rw [hg0, (norm_eq_zero_iff 0).mpr rfl]
    exact mul_nonneg (by norm_num) (norm_nonneg c)

/-- Useful norm bounds derived directly from `StepInv hSpec tr j`. -/
lemma p_norm_bounds {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    {j : ℕ} (hInv : StepInv hSpec tr j) :
    (7 / 8 : ℝ) * norm (tr.r j) ≤ norm (tr.p j) ∧
    norm (tr.p j) ^ 2 ≤ 2 * (L / μ) * normSq (tr.r j) := by
  have hμ : 0 < μ := hSpec.1
  have hK : 1 ≤ L / μ := (one_le_div hμ).mpr hSpec.2.1
  have hr_nn : 0 ≤ norm (tr.r j) := norm_nonneg _
  have hp_nn : 0 ≤ norm (tr.p j) := norm_nonneg _
  constructor
  · by_cases hr0 : tr.r j = 0
    · rw [hr0, (norm_eq_zero_iff 0).mpr rfl, mul_zero]; exact hp_nn
    · have hr_sq_pos : 0 < normSq (tr.r j) := normSq_pos_of_ne_zero hr0
      have hxi : -(1 / 8 : ℝ) ≤ xi tr j := (abs_le.mp hInv.xi_eighth).1
      have hdot : (7 / 8 : ℝ) * normSq (tr.r j) ≤ dot (tr.r j) (tr.p j) := by
        have h1 : dot (tr.r j) (tr.p j) = (1 + xi tr j) * normSq (tr.r j) := by
          unfold xi; field_simp [ne_of_gt hr_sq_pos]; ring
        nlinarith
      have hcs : dot (tr.r j) (tr.p j) ≤ norm (tr.r j) * norm (tr.p j) :=
        le_trans (le_abs_self _) (abs_dot_le _ _)
      rw [← norm_sq (tr.r j)] at hdot
      have hr_pos : 0 < norm (tr.r j) := norm_pos_of_ne_zero hr0
      nlinarith
  · have hlow : μ * normSq (tr.p j) ≤ dot (tr.p j) (matVec M (tr.p j)) := (hSpec.2.2.2 (tr.p j)).1
    have hup : dot (tr.p j) (matVec M (tr.p j)) ≤ 2 * L * normSq (tr.r j) := hInv.pM_le
    have hsq : norm (tr.p j) ^ 2 = normSq (tr.p j) := norm_sq _
    rw [hsq]
    have hdiv : μ * normSq (tr.p j) ≤ 2 * L * normSq (tr.r j) := le_trans hlow hup
    rw [← le_div_iff₀' hμ] at hdiv
    calc normSq (tr.p j) ≤ 2 * L * normSq (tr.r j) / μ := hdiv
      _ = 2 * (L / μ) * normSq (tr.r j) := by ring

/-- **Lemma A**: Step-size `α_j` and multiplier rounding bounds `δ_{α,j}`, `δ_{β,j}`. -/
lemma lemmaA_bounds {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hrj : tr.r j ≠ 0) (hInv : StepInv hSpec tr j) :
    0 < dot (tr.p j) (tr.q j) ∧
    dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0 ∧
    |deltaAlpha tr j| ≤ (2 * (L / μ) + 3) * gamma_n ∧
    |deltaAlpha tr j| ≤ 1 / 100 ∧
    1 / (3 * L) ≤ tr.alpha j ∧
    tr.alpha j ≤ 4 / (3 * μ) := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hk_pos : 0 < (k_star : ℝ) := by linarith
  have hgn_pos : 0 < gamma_n := lt_of_lt_of_le hu_pos hu_le
  -- `eps / μ ≤ 1 / (960 K^2)`
  have heps_k : eps / μ ≤ 1 / (960 * K ^ 2) := by
    have h1 : 960 * K ^ 2 ≤ 120 * K * (k_star : ℝ) := by nlinarith
    exact le_trans heps_small (one_div_le_one_div_of_le (by positivity) h1)
  have heps_mu : eps ≤ μ / 960 := by
    have : eps / μ ≤ 1 / 960 := le_trans heps_k (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg K])
    rw [div_le_iff₀ hμ] at this
    linarith
  -- `gamma_n ≤ 1 / (192000 * K^5)`
  have hgn_k : gamma_n ≤ 1 / (192000 * K ^ 5) := by
    have hK_sq : 192000 * K ^ 5 ≤ 3000 * K ^ 3 * (k_star : ℝ) ^ 2 := by
      have hk2 : 64 * K ^ 2 ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk_ge, hK]
      have hK3_nn : 0 ≤ 3000 * K ^ 3 := by positivity
      nlinarith only [hk2, hK3_nn]
    exact le_trans hgn_small (one_div_le_one_div_of_le (by positivity) hK_sq)
  have hp_b := p_norm_bounds hSpec tr hInv
  have hr_sq_pos : 0 < normSq (tr.r j) := normSq_pos_of_ne_zero hrj
  -- Lower bound on `p_j^T q_j`
  have hpq_eq : dot (tr.p j) (tr.q j) = dot (tr.p j) (matVec M (tr.p j)) + dot (tr.p j) (tr.dq j) := by
    rw [tr.q_def j, dot_add_right]
  have h_pdq : |dot (tr.p j) (tr.dq j)| ≤ eps * normSq (tr.p j) := by
    calc |dot (tr.p j) (tr.dq j)| ≤ norm (tr.p j) * norm (tr.dq j) := abs_dot_le _ _
      _ ≤ norm (tr.p j) * (eps * norm (tr.p j)) := mul_le_mul_of_nonneg_left (tr.dq_bound j) (norm_nonneg _)
      _ = eps * norm (tr.p j) ^ 2 := by ring
      _ = eps * normSq (tr.p j) := by rw [norm_sq]
  have hpq_low_p : (μ - eps) * normSq (tr.p j) ≤ dot (tr.p j) (tr.q j) := by
    have h1 : μ * normSq (tr.p j) ≤ dot (tr.p j) (matVec M (tr.p j)) := (hSpec.2.2.2 (tr.p j)).1
    have h2 : -(eps * normSq (tr.p j)) ≤ dot (tr.p j) (tr.dq j) := (abs_le.mp h_pdq).1
    linarith
  have hp_low_sq : (49 / 64 : ℝ) * normSq (tr.r j) ≤ normSq (tr.p j) := by
    rw [← norm_sq (tr.p j), ← norm_sq (tr.r j)]
    have : (7 / 8 : ℝ) * norm (tr.r j) ≤ norm (tr.p j) := hp_b.1
    nlinarith [norm_nonneg (tr.r j), norm_nonneg (tr.p j)]
  have hpq_low_r : (49 / 64 : ℝ) * (μ - eps) * normSq (tr.r j) ≤ dot (tr.p j) (tr.q j) := by
    have hme : 0 < μ - eps := by linarith
    nlinarith
  have hpq_pos : 0 < dot (tr.p j) (tr.q j) := by
    have hme : 0 < μ - eps := by linarith
    have : 0 < (49 / 64 : ℝ) * (μ - eps) * normSq (tr.r j) := by positivity
    linarith
  -- Upper bound on `p_j^T q_j`
  have hpq_up_r : dot (tr.p j) (tr.q j) ≤ 2 * (L + K * eps) * normSq (tr.r j) := by
    have h1 : dot (tr.p j) (matVec M (tr.p j)) ≤ 2 * L * normSq (tr.r j) := hInv.pM_le
    have h2 : dot (tr.p j) (tr.dq j) ≤ eps * normSq (tr.p j) := (abs_le.mp h_pdq).2
    have h3 : normSq (tr.p j) ≤ 2 * K * normSq (tr.r j) := by rw [← norm_sq (tr.p j)]; exact hp_b.2
    nlinarith
  -- Bound `‖q j‖ ≤ (L + eps) * ‖p j‖`
  have hq_norm : norm (tr.q j) ≤ (L + eps) * norm (tr.p j) := by
    rw [tr.q_def j]
    calc norm (add (matVec M (tr.p j)) (tr.dq j))
        ≤ norm (matVec M (tr.p j)) + norm (tr.dq j) := norm_add_le _ _
      _ ≤ L * norm (tr.p j) + eps * norm (tr.p j) := add_le_add (norm_matVec_le hSpec _) (tr.dq_bound j)
      _ = (L + eps) * norm (tr.p j) := by ring
  -- Bound `|eta_sigma| ≤ gamma_n * (L + eps) / (μ - eps) ≤ 1 / 200`
  set pq := dot (tr.p j) (tr.q j)
  set eta := tr.Delta_sigma j / pq
  have h_eta_le : |eta| ≤ gamma_n * ((L + eps) / (μ - eps)) := by
    have hDs : |tr.Delta_sigma j| ≤ gamma_n * norm (tr.p j) * norm (tr.q j) := tr.Delta_sigma_bound j
    have hDs2 : |tr.Delta_sigma j| ≤ gamma_n * (L + eps) * normSq (tr.p j) := by
      rw [← norm_sq (tr.p j)]
      calc |tr.Delta_sigma j| ≤ gamma_n * norm (tr.p j) * norm (tr.q j) := hDs
        _ ≤ gamma_n * norm (tr.p j) * ((L + eps) * norm (tr.p j)) := by
            apply mul_le_mul_of_nonneg_left hq_norm
            exact mul_nonneg (le_of_lt hgn_pos) (norm_nonneg _)
        _ = gamma_n * (L + eps) * norm (tr.p j) ^ 2 := by ring
    have hme : 0 < μ - eps := by linarith
    have hp_sq_pos : 0 ≤ normSq (tr.p j) := normSq_nonneg _
    rw [abs_div, abs_of_pos hpq_pos, div_le_iff₀ hpq_pos]
    calc |tr.Delta_sigma j| ≤ gamma_n * (L + eps) * normSq (tr.p j) := hDs2
      _ = gamma_n * ((L + eps) / (μ - eps)) * ((μ - eps) * normSq (tr.p j)) := by
          field_simp [ne_of_gt hme]
      _ ≤ gamma_n * ((L + eps) / (μ - eps)) * pq := by
          apply mul_le_mul_of_nonneg_left hpq_low_p
          exact mul_nonneg (le_of_lt hgn_pos) (div_nonneg (by linarith) (le_of_lt hme))
  have h_ratio_le : (L + eps) / (μ - eps) ≤ (4 * K + 1) / 3 := by
    have hme : 0 < μ - eps := by linarith only [hμ, heps_mu]
    rw [div_le_div_iff₀ hme (by norm_num)]
    have h1 : L = K * μ := by
      dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
    have h_keps : K * eps ≤ μ / 960 := by
      have hK_le : K ≤ K ^ 2 := by nlinarith only [hK]
      have heps_k1 : eps / μ ≤ 1 / (960 * K) :=
        le_trans heps_k (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK_le]))
      rw [div_le_iff₀ hμ] at heps_k1
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
      have heps_b : eps ≤ μ / (960 * K) := by
        rw [le_div_iff₀ (by positivity)]
        calc eps * (960 * K) = (1 / (960 * K) * μ) * (960 * K) - (1 / (960 * K) * μ - eps) * (960 * K) := by ring
          _ ≤ (1 / (960 * K) * μ) * (960 * K) := by
            have : eps ≤ 1 / (960 * K) * μ := heps_k1
            nlinarith only [this, hK_pos]
          _ = μ := by field_simp [ne_of_gt hK_pos]
      calc K * eps ≤ K * (μ / (960 * K)) := mul_le_mul_of_nonneg_left heps_b (le_of_lt hK_pos)
        _ = μ / 960 := by field_simp [ne_of_gt hK_pos]
    nlinarith only [h1, h_keps, heps_mu, hμ, hK]
  have h_eta_half : |eta| ≤ 1 / 200 := by
    have h1 : gamma_n * ((L + eps) / (μ - eps)) ≤ gamma_n * ((4 * K + 1) / 3) :=
      mul_le_mul_of_nonneg_left h_ratio_le (le_of_lt hgn_pos)
    have h2 : gamma_n * ((4 * K + 1) / 3) ≤ 1 / 200 := by
      have hgn_b : gamma_n ≤ 1 / (192000 * K) := by
        have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
        have : 192000 * K ≤ 192000 * K ^ 5 := by nlinarith only [hK, hK4]
        exact le_trans hgn_k (one_div_le_one_div_of_le (by positivity) this)
      rw [le_div_iff₀ (by positivity)] at hgn_b
      nlinarith only [hgn_b, hK, hgn_pos]
    exact le_trans h_eta_le (le_trans h1 h2)
  have hsigma_ne : pq + tr.Delta_sigma j ≠ 0 := by
    have h1 : -(1 / 200 : ℝ) ≤ eta := (abs_le.mp h_eta_half).1
    have h2 : 0 < pq * (1 + eta) := mul_pos hpq_pos (by linarith)
    have h3 : pq * (1 + eta) = pq + tr.Delta_sigma j := by
      dsimp [eta]; field_simp [ne_of_gt hpq_pos]
    linarith
  -- Bound `|deltaAlpha tr j|`
  have hda_le : |deltaAlpha tr j| ≤ (2 * K + 3) * gamma_n := by
    unfold deltaAlpha
    set num := tr.theta_rho j + tr.theta_alpha j + tr.theta_rho j * tr.theta_alpha j - eta
    have h1eta_pos : (199 / 200 : ℝ) ≤ 1 + eta := by linarith only [(abs_le.mp h_eta_half).1]
    have h_eta_r : |eta| ≤ gamma_n * ((4 * K + 1) / 3) :=
      le_trans h_eta_le (mul_le_mul_of_nonneg_left h_ratio_le (le_of_lt hgn_pos))
    have hnum : |num| ≤ gamma_n + u + gamma_n * u + gamma_n * ((4 * K + 1) / 3) := by
      have htr := tr.theta_rho_bound j
      have hta := tr.theta_alpha_bound j
      have htr_ta : |tr.theta_rho j * tr.theta_alpha j| ≤ gamma_n * u := by
        rw [abs_mul]; exact mul_le_mul htr hta (abs_nonneg _) (le_of_lt hgn_pos)
      have ha1 := abs_sub (tr.theta_rho j + tr.theta_alpha j + tr.theta_rho j * tr.theta_alpha j) eta
      have ha2 := abs_add_le (tr.theta_rho j + tr.theta_alpha j) (tr.theta_rho j * tr.theta_alpha j)
      have ha3 := abs_add_le (tr.theta_rho j) (tr.theta_alpha j)
      dsimp only [num]
      linarith only [ha1, ha2, ha3, htr, hta, htr_ta, h_eta_r]
    have h1eta_gt0 : 0 < 1 + eta := by linarith only [h1eta_pos]
    rw [abs_div, abs_of_pos h1eta_gt0, div_le_iff₀ h1eta_gt0]
    have hgu : gamma_n * u ≤ gamma_n := by
      have hgn1 : gamma_n ≤ 1 := by
        have hK5 : 1 ≤ K ^ 5 := one_le_pow₀ hK
        have : 1 ≤ 192000 * K ^ 5 := by nlinarith only [hK5]
        exact le_trans hgn_k (div_le_one_of_le₀ (by linarith only [this]) (by positivity))
      nlinarith only [hu_pos, hu_le, hgn1, hgn_pos]
    have h_nonneg : 0 ≤ (2 * K + 3) * gamma_n := by positivity
    dsimp only [num, eta, pq] at hnum h1eta_pos ⊢
    nlinarith only [hnum, h1eta_pos, hK, hu_le, hgn_pos, hgu, h_nonneg]
  have hda_small : |deltaAlpha tr j| ≤ 1 / 100 := by
    have h1 : (2 * K + 3) * gamma_n ≤ (2 * K + 3) * (1 / (192000 * K)) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith only [hK])
      have : 192000 * K ≤ 192000 * K ^ 5 := by
        have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
        nlinarith only [hK, hK4]
      exact le_trans hgn_k (one_div_le_one_div_of_le (by positivity) this)
    have h2 : (2 * K + 3) * (1 / (192000 * K)) ≤ 1 / 100 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith only [hK]
    exact le_trans hda_le (le_trans h1 h2)
  -- Step-size bounds `1/(3L) ≤ alpha j ≤ 2/μ`
  have ha_eq : tr.alpha j = (normSq (tr.r j) / pq) * (1 + deltaAlpha tr j) :=
    alpha_eq_mul_one_add_deltaAlpha tr j (ne_of_gt hpq_pos) hsigma_ne
  have h_keps : K * eps ≤ L / 960 := by
    have hK_le : K ≤ K ^ 2 := by nlinarith only [hK]
    have h1 : eps / μ ≤ 1 / (960 * K) :=
      le_trans heps_k (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK_le]))
    rw [div_le_iff₀ hμ] at h1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
    have heps_b : eps ≤ μ / (960 * K) := by
      rw [le_div_iff₀ (by positivity)]
      calc eps * (960 * K) ≤ (1 / (960 * K) * μ) * (960 * K) := by nlinarith only [h1, hK_pos]
        _ = μ := by field_simp [ne_of_gt hK_pos]
    calc K * eps ≤ K * (μ / (960 * K)) := mul_le_mul_of_nonneg_left heps_b (le_of_lt hK_pos)
      _ = μ / 960 := by field_simp [ne_of_gt hK_pos]
      _ ≤ L / 960 := by linarith only [hSpec.2.1]
  have ha_low : 1 / (3 * L) ≤ tr.alpha j := by
    rw [ha_eq]
    have h1da : (99 / 100 : ℝ) ≤ 1 + deltaAlpha tr j := by linarith only [(abs_le.mp hda_small).1]
    have hL_ke : 2 * (L + K * eps) ≤ (2.5 : ℝ) * L := by linarith only [h_keps, hL]
    have hpq_u2 : pq ≤ (2.5 : ℝ) * L * normSq (tr.r j) := by
      nlinarith only [hpq_up_r, hL_ke, normSq_nonneg (tr.r j)]
    have h_div : 1 / ((2.5 : ℝ) * L) ≤ normSq (tr.r j) / pq := by
      rw [div_le_div_iff₀ (by positivity) hpq_pos]
      nlinarith only [hpq_u2, hr_sq_pos]
    calc 1 / (3 * L) ≤ (1 / ((2.5 : ℝ) * L)) * (99 / 100) := by
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hL]
      _ ≤ (normSq (tr.r j) / pq) * (1 + deltaAlpha tr j) :=
          mul_le_mul h_div h1da (by norm_num) (div_nonneg (normSq_nonneg _) (le_of_lt hpq_pos))
  have ha_up : tr.alpha j ≤ 4 / (3 * μ) := by
    rw [ha_eq]
    have h1da : 1 + deltaAlpha tr j ≤ (101 / 100 : ℝ) := by linarith only [(abs_le.mp hda_small).2]
    have h_me : (959 / 960 : ℝ) * μ ≤ μ - eps := by linarith only [heps_mu]
    have hpq_l : (49 / 64 : ℝ) * ((959 / 960 : ℝ) * μ) * normSq (tr.r j) ≤ pq := by
      nlinarith only [hpq_low_r, h_me, normSq_nonneg (tr.r j)]
    have h_div : normSq (tr.r j) / pq ≤ 1 / ((49 / 64 : ℝ) * (959 / 960 : ℝ) * μ) := by
      rw [div_le_div_iff₀ hpq_pos (by positivity)]
      nlinarith only [hpq_l, hr_sq_pos]
    calc (normSq (tr.r j) / pq) * (1 + deltaAlpha tr j)
        ≤ (1 / ((49 / 64 : ℝ) * (959 / 960 : ℝ) * μ)) * (101 / 100) :=
          mul_le_mul h_div h1da (by linarith only [(abs_le.mp hda_small).1]) (by positivity)
      _ ≤ 4 / (3 * μ) := by
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
          linarith only [hμ]
  exact ⟨hpq_pos, hsigma_ne, hda_le, hda_small, ha_low, ha_up⟩

/-- Multiplier rounding bound `|deltaBeta tr j| ≤ 4 * gamma_n ≤ 1 / 100`. -/
lemma deltaBeta_bounds {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    (j : ℕ) :
    1 + tr.theta_rho j ≠ 0 ∧
    |deltaBeta tr j| ≤ 4 * gamma_n ∧
    |deltaBeta tr j| ≤ 1 / 100 := by
  have hμ : 0 < μ := hSpec.1
  have hK : 1 ≤ L / μ := (one_le_div hμ).mpr hSpec.2.1
  have hgn_pos : 0 < gamma_n := lt_of_lt_of_le hu_pos hu_le
  have hgn_b : gamma_n ≤ 1 / 192000 := by
    have hK3 : 1 ≤ (L / μ) ^ 3 := one_le_pow₀ hK
    have hk2 : 64 ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk_ge, hK]
    have h1 : 192000 ≤ 3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2 := by nlinarith only [hK3, hk2]
    exact le_trans hgn_small (one_div_le_one_div_of_le (by positivity) h1)
  have htr_j := tr.theta_rho_bound j
  have htr_n := tr.theta_rho_bound (j + 1)
  have htb := tr.theta_beta_bound j
  have h1tr : (199 / 200 : ℝ) ≤ 1 + tr.theta_rho j := by linarith only [(abs_le.mp htr_j).1, hgn_b]
  have htr_ne : 1 + tr.theta_rho j ≠ 0 := by linarith only [h1tr]
  have hdb_le : |deltaBeta tr j| ≤ 4 * gamma_n := by
    unfold deltaBeta
    set num := tr.theta_rho (j + 1) + tr.theta_beta j + tr.theta_rho (j + 1) * tr.theta_beta j - tr.theta_rho j
    have hprod : |tr.theta_rho (j + 1) * tr.theta_beta j| ≤ gamma_n * u := by
      rw [abs_mul]; exact mul_le_mul htr_n htb (abs_nonneg _) (le_of_lt hgn_pos)
    have hnum : |num| ≤ gamma_n + u + gamma_n * u + gamma_n := by
      have ha1 := abs_sub (tr.theta_rho (j + 1) + tr.theta_beta j + tr.theta_rho (j + 1) * tr.theta_beta j) (tr.theta_rho j)
      have ha2 := abs_add_le (tr.theta_rho (j + 1) + tr.theta_beta j) (tr.theta_rho (j + 1) * tr.theta_beta j)
      have ha3 := abs_add_le (tr.theta_rho (j + 1)) (tr.theta_beta j)
      dsimp only [num]
      linarith only [ha1, ha2, ha3, htr_n, htb, hprod, htr_j]
    have hgu : gamma_n * u ≤ gamma_n * (1 / 192000) := by
      nlinarith only [hu_le, hgn_b, hgn_pos]
    rw [abs_div, abs_of_pos (by linarith only [h1tr] : 0 < 1 + tr.theta_rho j),
        div_le_iff₀ (by linarith only [h1tr] : 0 < 1 + tr.theta_rho j)]
    dsimp only [num] at hnum
    nlinarith only [hnum, h1tr, hu_le, hgu, hgn_pos]
  have hdb_small : |deltaBeta tr j| ≤ 1 / 100 := by linarith only [hdb_le, hgn_b]
  exact ⟨htr_ne, hdb_le, hdb_small⟩

/-- **Lemma E**: Noise-floor-free Lyapunov contraction `Phi (r (j+1)) ≤ (1 - 1/(6K)) * Phi (r j)`. -/
lemma lemmaE_contraction {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hrj : tr.r j ≠ 0) (hInv : StepInv hSpec tr j) :
    Phi hSpec.2.2.1 (tr.r (j + 1)) ≤ (1 - 1 / (6 * (L / μ))) * Phi hSpec.2.2.1 (tr.r j) ∧
    norm (tr.r (j + 1)) ≤ Real.sqrt (L / μ) * norm (tr.r j) ∧
    norm (tr.dr j) ≤ 12 * (L / μ) * Real.sqrt (2 * (L / μ)) * u * norm (tr.r j) := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hA := lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  rcases hA with ⟨hpq_pos, hsigma_ne, _, hda_small, ha_low, ha_up⟩
  have ha_pos : 0 < tr.alpha j := lt_of_lt_of_le (by positivity) ha_low
  have ha_ne : tr.alpha j ≠ 0 := ne_of_gt ha_pos
  have hp_b := p_norm_bounds hSpec tr hInv
  have hp_le_sK : norm (tr.p j) ≤ Real.sqrt (2 * K) * norm (tr.r j) := by
    have hsq : norm (tr.p j) ^ 2 ≤ (Real.sqrt (2 * K) * norm (tr.r j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq (tr.r j)]
      exact hp_b.2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  -- Smallness bounds on `eps/μ` and `u`
  have heps_k : eps / μ ≤ 1 / (960 * K ^ 2) := by
    have h1 : 960 * K ^ 2 ≤ 120 * K * (k_star : ℝ) := by nlinarith only [hk_ge, hK_pos]
    exact le_trans heps_small (one_div_le_one_div_of_le (by positivity) h1)
  have heps_k1 : eps / μ ≤ 1 / (960 * K) := by
    have hK_le : K ≤ K ^ 2 := by nlinarith only [hK]
    exact le_trans heps_k (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK_le]))
  have heps_mu : eps ≤ μ / 960 := by
    have : eps / μ ≤ 1 / 960 := le_trans heps_k1 (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK]))
    rw [div_le_iff₀ hμ] at this; linarith only [this]
  have hgn_k : gamma_n ≤ 1 / (192000 * K ^ 5) := by
    have hk2 : 64 * K ^ 2 ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk_ge, hK]
    have hK3 : 0 ≤ 3000 * K ^ 3 := by positivity
    exact le_trans hgn_small (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk2, hK3]))
  have hu_k5 : u ≤ 1 / (192000 * K ^ 5) := le_trans hu_le hgn_k
  -- Bound `norm (tr.dr j)`
  have hq_norm : norm (tr.q j) ≤ (L + eps) * norm (tr.p j) := by
    rw [tr.q_def j]
    calc norm (add (matVec M (tr.p j)) (tr.dq j))
        ≤ norm (matVec M (tr.p j)) + norm (tr.dq j) := norm_add_le _ _
      _ ≤ L * norm (tr.p j) + eps * norm (tr.p j) := add_le_add (norm_matVec_le hSpec _) (tr.dq_bound j)
      _ = (L + eps) * norm (tr.p j) := by ring
  have h_a_Lp : tr.alpha j * (L + eps) ≤ 2 * K * (1 + 1 / 960) := by
    have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
    have hLeps : L + eps ≤ K * μ * (1 + 1 / 960) := by nlinarith only [hL_eq, heps_mu, hK, hμ]
    calc tr.alpha j * (L + eps) ≤ (4 / (3 * μ)) * (K * μ * (1 + 1 / 960)) :=
          mul_le_mul ha_up hLeps (by linarith) (by positivity)
      _ ≤ (2 / μ) * (K * μ * (1 + 1 / 960)) := by
          have : 4 / (3 * μ) ≤ 2 / μ := by rw [div_le_div_iff₀ (by positivity) hμ]; linarith only [hμ]
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 * K * (1 + 1 / 960) := by field_simp [ne_of_gt hμ]
  have hsK_ge : 1 ≤ Real.sqrt (2 * K) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hK])
  have hdr_le : norm (tr.dr j) ≤ 12 * K * Real.sqrt (2 * K) * u * norm (tr.r j) := by
    have hdr := tr.dr_bound j
    have haq : |tr.alpha j| * norm (tr.q j) ≤ 2 * K * (1 + 1 / 960) * Real.sqrt (2 * K) * norm (tr.r j) := by
      rw [abs_of_pos ha_pos]
      calc tr.alpha j * norm (tr.q j) ≤ tr.alpha j * ((L + eps) * norm (tr.p j)) :=
            mul_le_mul_of_nonneg_left hq_norm (le_of_lt ha_pos)
        _ = (tr.alpha j * (L + eps)) * norm (tr.p j) := by ring
        _ ≤ (2 * K * (1 + 1 / 960)) * (Real.sqrt (2 * K) * norm (tr.r j)) :=
            mul_le_mul h_a_Lp hp_le_sK (norm_nonneg _) (by positivity)
        _ = 2 * K * (1 + 1 / 960) * Real.sqrt (2 * K) * norm (tr.r j) := by ring
    have h1r : norm (tr.r j) ≤ K * Real.sqrt (2 * K) * norm (tr.r j) := by
      have h1 : 1 ≤ K * Real.sqrt (2 * K) := by nlinarith only [hK, hsK_ge]
      nlinarith only [h1, norm_nonneg (tr.r j)]
    calc norm (tr.dr j) ≤ 3 * u * (norm (tr.r j) + |tr.alpha j| * norm (tr.q j)) := hdr
      _ ≤ 3 * u * (K * Real.sqrt (2 * K) * norm (tr.r j) +
            2 * K * (1 + 1 / 960) * Real.sqrt (2 * K) * norm (tr.r j)) := by
          apply mul_le_mul_of_nonneg_left (add_le_add h1r haq) (by positivity)
      _ ≤ 12 * K * Real.sqrt (2 * K) * u * norm (tr.r j) := by
          have hnn : 0 ≤ K * Real.sqrt (2 * K) * u * norm (tr.r j) :=
            mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hK_pos) (Real.sqrt_nonneg _)) (le_of_lt hu_pos)) (norm_nonneg _)
          nlinarith only [hnn]
  -- Now bound each perturbation term in `lemmaE_identity` in units of `aj * normSq (tr.r j)`
  have hid := lemmaE_identity hSpec tr j (ne_of_gt hpq_pos) hsigma_ne ha_ne
  set aj := tr.alpha j
  set rj := tr.r j
  set pj := tr.p j
  set dqj := tr.dq j
  set drj := tr.dr j
  have hr_sq_nn : 0 ≤ normSq rj := normSq_nonneg _
  have hdq_norm : norm dqj ≤ eps * Real.sqrt (2 * K) * norm rj := by
    calc norm dqj ≤ eps * norm pj := tr.dq_bound j
      _ ≤ eps * (Real.sqrt (2 * K) * norm rj) := mul_le_mul_of_nonneg_left hp_le_sK heps_nn
      _ = eps * Real.sqrt (2 * K) * norm rj := by ring
  -- Term 1: `-aj * normSq rj * (1 + 2 * xi - da) ≤ -0.74 * aj * normSq rj`
  have hmain_term : -aj * normSq rj * (1 + 2 * xi tr j - deltaAlpha tr j) ≤ -(74 / 100 : ℝ) * aj * normSq rj := by
    have hxi : -(1 / 8 : ℝ) ≤ xi tr j := (abs_le.mp hInv.xi_eighth).1
    have hda : deltaAlpha tr j ≤ 1 / 100 := (abs_le.mp (lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv).2.2.2.1).2
    have hcoef : (74 / 100 : ℝ) ≤ 1 + 2 * xi tr j - deltaAlpha tr j := by linarith only [hxi, hda]
    have haj_nn : 0 ≤ aj * normSq rj := mul_nonneg (le_of_lt ha_pos) hr_sq_nn
    nlinarith only [hcoef, haj_nn]
  -- Term 2-4 (`dqj` terms): bounded by `(2 * √(2K) * (eps/μ) + 4 * K * (eps/μ) + 4 * K * (eps/μ)^2) * aj * normSq rj ≤ 0.05 * aj * normSq rj`
  have hdq_terms : -2 * aj * dot rj (Minv hSpec.2.2.1 dqj) + aj ^ 2 * dot pj dqj + aj ^ 2 * Phi hSpec.2.2.1 dqj ≤
      (1 / 20 : ℝ) * aj * normSq rj := by
    have ht2 : -2 * aj * dot rj (Minv hSpec.2.2.1 dqj) ≤ 2 * aj * (1 / μ) * norm rj * norm dqj := by
      have h1 := abs_dot_Minv_le hSpec rj dqj
      have h2 := (abs_le.mp h1).1
      nlinarith only [h2, ha_pos]
    have ht2b : 2 * aj * (1 / μ) * norm rj * norm dqj ≤ aj * normSq rj * (2 * Real.sqrt (2 * K) * (eps / μ)) := by
      have h_eq : norm rj * (eps * Real.sqrt (2 * K) * norm rj) = normSq rj * (eps * Real.sqrt (2 * K)) := by
        rw [← norm_sq rj]; ring
      have hmul : 2 * aj * (1 / μ) * (norm rj * norm dqj) ≤ 2 * aj * (1 / μ) * (normSq rj * (eps * Real.sqrt (2 * K))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc norm rj * norm dqj ≤ norm rj * (eps * Real.sqrt (2 * K) * norm rj) :=
              mul_le_mul_of_nonneg_left hdq_norm (norm_nonneg _)
          _ = normSq rj * (eps * Real.sqrt (2 * K)) := h_eq
      calc 2 * aj * (1 / μ) * norm rj * norm dqj = 2 * aj * (1 / μ) * (norm rj * norm dqj) := by ring
        _ ≤ 2 * aj * (1 / μ) * (normSq rj * (eps * Real.sqrt (2 * K))) := hmul
        _ = aj * normSq rj * (2 * Real.sqrt (2 * K) * (eps / μ)) := by ring
    have ht3 : aj ^ 2 * dot pj dqj ≤ aj * normSq rj * (4 * K * (eps / μ)) := by
      have h1 : dot pj dqj ≤ norm pj * norm dqj := le_trans (le_abs_self _) (abs_dot_le _ _)
      have h2 : norm pj * norm dqj ≤ 2 * K * eps * normSq rj := by
        calc norm pj * norm dqj ≤ norm pj * (eps * norm pj) :=
              mul_le_mul_of_nonneg_left (tr.dq_bound j) (norm_nonneg _)
          _ = eps * norm pj ^ 2 := by ring
          _ ≤ eps * (2 * K * normSq rj) := mul_le_mul_of_nonneg_left hp_b.2 heps_nn
          _ = 2 * K * eps * normSq rj := by ring
      have h3 : aj ^ 2 * dot pj dqj ≤ aj * (2 / μ) * (2 * K * eps * normSq rj) := by
        have h_aj_pq : aj ^ 2 * dot pj dqj = aj * (aj * dot pj dqj) := by ring
        rw [h_aj_pq, mul_assoc aj (2 / μ)]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt ha_pos)
        have ha_up2 : aj ≤ 2 / μ := le_trans ha_up (by rw [div_le_div_iff₀ (by positivity) hμ]; linarith only [hμ])
        calc aj * dot pj dqj ≤ aj * (2 * K * eps * normSq rj) := mul_le_mul_of_nonneg_left (le_trans h1 h2) (le_of_lt ha_pos)
          _ ≤ (2 / μ) * (2 * K * eps * normSq rj) := mul_le_mul_of_nonneg_right ha_up2 (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) heps_nn) hr_sq_nn)
      calc aj ^ 2 * dot pj dqj ≤ aj * (2 / μ) * (2 * K * eps * normSq rj) := h3
        _ = aj * normSq rj * (4 * K * (eps / μ)) := by ring
    have ht4 : aj ^ 2 * Phi hSpec.2.2.1 dqj ≤ aj * normSq rj * (4 * K * (eps / μ) ^ 2) := by
      have h1 : Phi hSpec.2.2.1 dqj ≤ (1 / μ) * normSq dqj := (Phi_bounds hSpec dqj).2
      have h2 : normSq dqj ≤ 2 * K * eps ^ 2 * normSq rj := by
        rw [← norm_sq dqj]
        have : norm dqj ^ 2 ≤ (eps * Real.sqrt (2 * K) * norm rj) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hdq_norm 2
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), norm_sq rj] at this
        linarith only [this]
      have h3 : aj ^ 2 * Phi hSpec.2.2.1 dqj ≤ aj * (2 / μ) * ((1 / μ) * (2 * K * eps ^ 2 * normSq rj)) := by
        rw [show aj ^ 2 * Phi hSpec.2.2.1 dqj = aj * (aj * Phi hSpec.2.2.1 dqj) by ring, mul_assoc aj (2 / μ)]
        apply mul_le_mul_of_nonneg_left _ (le_of_lt ha_pos)
        have ha_up2 : aj ≤ 2 / μ := le_trans ha_up (by rw [div_le_div_iff₀ (by positivity) hμ]; linarith only [hμ])
        calc aj * Phi hSpec.2.2.1 dqj ≤ aj * ((1 / μ) * (2 * K * eps ^ 2 * normSq rj)) := by
              apply mul_le_mul_of_nonneg_left _ (le_of_lt ha_pos)
              exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ ≤ (2 / μ) * ((1 / μ) * (2 * K * eps ^ 2 * normSq rj)) :=
              mul_le_mul_of_nonneg_right ha_up2 (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (sq_nonneg _)) hr_sq_nn))
      calc aj ^ 2 * Phi hSpec.2.2.1 dqj ≤ aj * (2 / μ) * ((1 / μ) * (2 * K * eps ^ 2 * normSq rj)) := h3
        _ = aj * normSq rj * (4 * K * (eps / μ) ^ 2) := by ring
    have hsK_le : Real.sqrt (2 * K) ≤ 2 * K := by
      have hsq : Real.sqrt (2 * K) ^ 2 ≤ (2 * K) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith only [hK]
      exact le_of_sq_le_sq hsq (by positivity)
    have hcoef_dq : 2 * Real.sqrt (2 * K) * (eps / μ) + 4 * K * (eps / μ) + 4 * K * (eps / μ) ^ 2 ≤ 1 / 20 := by
      have h_eps_mu_nn : 0 ≤ eps / μ := div_nonneg heps_nn (le_of_lt hμ)
      have h_sq : (eps / μ) ^ 2 ≤ eps / μ := by
        have : eps / μ ≤ 1 := le_trans heps_k1 (div_le_one_of_le₀ (by linarith only [hK]) (by positivity))
        nlinarith only [h_eps_mu_nn, this]
      have h_k_eps : K * (eps / μ) ≤ 1 / 960 := by
        rw [mul_comm, ← le_div_iff₀ hK_pos, div_div]; exact heps_k1
      nlinarith only [hsK_le, h_eps_mu_nn, h_sq, h_k_eps, hK]
    have h_aj_r_nn : 0 ≤ aj * normSq rj := mul_nonneg (le_of_lt ha_pos) hr_sq_nn
    linarith only [ht2, ht2b, ht3, ht4, mul_le_mul_of_nonneg_left hcoef_dq h_aj_r_nn]
  -- Terms 5-8 (`drj` terms): bounded by `(1 / 10 : ℝ) * aj * normSq rj`
  have hdr_terms : 2 * dot rj (Minv hSpec.2.2.1 drj) - 2 * aj * dot pj drj -
      2 * aj * dot dqj (Minv hSpec.2.2.1 drj) + Phi hSpec.2.2.1 drj ≤ (1 / 10 : ℝ) * aj * normSq rj := by
    -- Express `1 / μ = K / L ≤ 3 * K * aj`
    have h_inv_mu : 1 / μ ≤ 3 * K * aj := by
      have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
      calc 1 / μ = (3 * K) * (1 / (3 * L)) := by
            rw [hL_eq]; field_simp [ne_of_gt hμ, ne_of_gt hK_pos]
        _ ≤ (3 * K) * aj := mul_le_mul_of_nonneg_left ha_low (by positivity)
    have h_s2K_le : Real.sqrt (2 * K) ≤ 2 * K := by
      have hsq : Real.sqrt (2 * K) ^ 2 ≤ (2 * K) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith only [hK]
      exact le_of_sq_le_sq hsq (by positivity)
    have hdr_s : norm drj ≤ 24 * K ^ 2 * u * norm rj := by
      have h1 : 12 * K * Real.sqrt (2 * K) ≤ 24 * K ^ 2 := by nlinarith only [h_s2K_le, hK]
      calc norm drj ≤ 12 * K * Real.sqrt (2 * K) * u * norm rj := hdr_le
        _ ≤ 24 * K ^ 2 * u * norm rj := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right h1 (le_of_lt hu_pos)
    have hu_k3 : K ^ 3 * u ≤ 1 / 192000 := by
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have hu_b : u ≤ 1 / (192000 * K ^ 3) := by
        have : 192000 * K ^ 3 ≤ 192000 * K ^ 5 := by nlinarith only [hK2, pow_nonneg (le_of_lt hK_pos) 3]
        exact le_trans hu_k5 (one_div_le_one_div_of_le (by positivity) this)
      rw [le_div_iff₀ (by positivity)] at hu_b
      linarith only [hu_b]
    have ht5 : 2 * dot rj (Minv hSpec.2.2.1 drj) ≤ aj * normSq rj * (144 * K ^ 3 * u) := by
      have h1 : dot rj (Minv hSpec.2.2.1 drj) ≤ (1 / μ) * norm rj * norm drj :=
        le_trans (le_abs_self _) (abs_dot_Minv_le hSpec rj drj)
      have h2 : norm rj * norm drj ≤ 24 * K ^ 2 * u * normSq rj := by
        rw [← norm_sq rj]
        calc norm rj * norm drj ≤ norm rj * (24 * K ^ 2 * u * norm rj) :=
              mul_le_mul_of_nonneg_left hdr_s (norm_nonneg _)
          _ = 24 * K ^ 2 * u * norm rj ^ 2 := by ring
      calc 2 * dot rj (Minv hSpec.2.2.1 drj) ≤ 2 * (1 / μ) * (norm rj * norm drj) := by linarith only [h1]
        _ ≤ 2 * (3 * K * aj) * (24 * K ^ 2 * u * normSq rj) := by
            exact mul_le_mul (mul_le_mul_of_nonneg_left h_inv_mu (by norm_num)) h2
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (le_of_lt ha_pos)))
        _ = aj * normSq rj * (144 * K ^ 3 * u) := by ring
    have ht6 : -2 * aj * dot pj drj ≤ aj * normSq rj * (96 * K ^ 3 * u) := by
      have h1 : -(norm pj * norm drj) ≤ dot pj drj := (abs_le.mp (abs_dot_le pj drj)).1
      have h2 : norm pj * norm drj ≤ 48 * K ^ 3 * u * normSq rj := by
        rw [← norm_sq rj]
        have hp_nn : 0 ≤ Real.sqrt (2 * K) * norm rj := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        have hdr_nn : 0 ≤ 24 * K ^ 2 * u * norm rj :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hK_pos) 2)) (le_of_lt hu_pos)) (norm_nonneg _)
        calc norm pj * norm drj ≤ (Real.sqrt (2 * K) * norm rj) * (24 * K ^ 2 * u * norm rj) :=
              mul_le_mul hp_le_sK hdr_s (norm_nonneg _) hp_nn
          _ ≤ (2 * K * norm rj) * (24 * K ^ 2 * u * norm rj) := by
              apply mul_le_mul_of_nonneg_right _ hdr_nn
              exact mul_le_mul_of_nonneg_right h_s2K_le (norm_nonneg _)
          _ = 48 * K ^ 3 * u * norm rj ^ 2 := by ring
      nlinarith only [h1, h2, ha_pos]
    have ht7 : -2 * aj * dot dqj (Minv hSpec.2.2.1 drj) ≤ aj * normSq rj * (96 * K ^ 3 * u) := by
      have h1 : -((1 / μ) * norm dqj * norm drj) ≤ dot dqj (Minv hSpec.2.2.1 drj) :=
        (abs_le.mp (abs_dot_Minv_le hSpec dqj drj)).1
      have hdq_le_r : norm dqj ≤ 2 * K * eps * norm rj := by
        calc norm dqj ≤ eps * Real.sqrt (2 * K) * norm rj := hdq_norm
          _ ≤ eps * (2 * K) * norm rj := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact mul_le_mul_of_nonneg_left h_s2K_le heps_nn
          _ = 2 * K * eps * norm rj := by ring
      have heps_le_mu : eps ≤ μ := by linarith only [heps_mu, hμ]
      have h2 : (1 / μ) * norm dqj * norm drj ≤ 48 * K ^ 3 * u * normSq rj := by
        rw [← norm_sq rj]
        have h_dq_mu : (1 / μ) * norm dqj ≤ 2 * K * norm rj := by
          calc (1 / μ) * norm dqj ≤ (1 / μ) * (2 * K * eps * norm rj) :=
                mul_le_mul_of_nonneg_left hdq_le_r (by positivity)
            _ = 2 * K * (eps / μ) * norm rj := by ring
            _ ≤ 2 * K * 1 * norm rj := by
                have h_em : eps / μ ≤ 1 := (div_le_one hμ).mpr heps_le_mu
                apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                exact mul_le_mul_of_nonneg_left h_em (by positivity)
            _ = 2 * K * norm rj := by ring
        have h2K_nn : 0 ≤ 2 * K * norm rj := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (norm_nonneg _)
        calc (1 / μ) * norm dqj * norm drj ≤ (2 * K * norm rj) * (24 * K ^ 2 * u * norm rj) :=
              mul_le_mul h_dq_mu hdr_s (norm_nonneg _) h2K_nn
          _ = 48 * K ^ 3 * u * norm rj ^ 2 := by ring
      nlinarith only [h1, h2, ha_pos]
    have ht8 : Phi hSpec.2.2.1 drj ≤ aj * normSq rj * (1728 * K ^ 3 * u) := by
      have h1 : Phi hSpec.2.2.1 drj ≤ (1 / μ) * normSq drj := (Phi_bounds hSpec drj).2
      have h2 : normSq drj ≤ (24 * K ^ 2 * u) ^ 2 * normSq rj := by
        rw [← norm_sq drj, ← norm_sq rj]
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hdr_s 2
        nlinarith only [hsq]
      have h_k2_u : K ^ 2 * u ≤ 1 := by
        have hK3 : K ^ 2 ≤ K ^ 3 := by nlinarith only [hK]
        have : K ^ 2 * u ≤ K ^ 3 * u := mul_le_mul_of_nonneg_right hK3 (le_of_lt hu_pos)
        linarith only [this, hu_k3]
      have h_sq_u : (24 * K ^ 2 * u) ^ 2 ≤ 576 * K ^ 2 * u := by
        have : (24 * K ^ 2 * u) ^ 2 = 576 * (K ^ 2 * u) * (K ^ 2 * u) := by ring
        rw [this]
        have hnn : 0 ≤ 576 * (K ^ 2 * u) := by positivity
        nlinarith only [h_k2_u, hnn]
      calc Phi hSpec.2.2.1 drj ≤ (1 / μ) * ((576 * K ^ 2 * u) * normSq rj) := by
            exact le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (mul_le_mul_of_nonneg_right h_sq_u hr_sq_nn)) (by positivity))
        _ ≤ (3 * K * aj) * ((576 * K ^ 2 * u) * normSq rj) := by
            exact mul_le_mul_of_nonneg_right h_inv_mu (by positivity)
        _ = aj * normSq rj * (1728 * K ^ 3 * u) := by ring
    have h_aj_r_nn : 0 ≤ aj * normSq rj := mul_nonneg (le_of_lt ha_pos) hr_sq_nn
    have hcoef_dr : (144 + 96 + 96 + 1728) * (K ^ 3 * u) ≤ 1 / 10 := by
      linarith only [hu_k3]
    calc 2 * dot rj (Minv hSpec.2.2.1 drj) - 2 * aj * dot pj drj -
          2 * aj * dot dqj (Minv hSpec.2.2.1 drj) + Phi hSpec.2.2.1 drj
        ≤ aj * normSq rj * (144 * K ^ 3 * u) + aj * normSq rj * (96 * K ^ 3 * u) +
          aj * normSq rj * (96 * K ^ 3 * u) + aj * normSq rj * (1728 * K ^ 3 * u) := by
            linarith only [ht5, ht6, ht7, ht8]
      _ = aj * normSq rj * ((144 + 96 + 96 + 1728) * (K ^ 3 * u)) := by ring
      _ ≤ aj * normSq rj * (1 / 10) := mul_le_mul_of_nonneg_left hcoef_dr h_aj_r_nn
      _ = (1 / 10 : ℝ) * aj * normSq rj := by ring
  -- Combine all terms: `Phi (r (j+1)) - Phi rj ≤ -(1/2) * aj * normSq rj`
  have hPhi_drop : Phi hSpec.2.2.1 (tr.r (j + 1)) - Phi hSpec.2.2.1 rj ≤ -(1 / 2 : ℝ) * aj * normSq rj := by
    have h_aj_r_nn : 0 ≤ aj * normSq rj := mul_nonneg (le_of_lt ha_pos) hr_sq_nn
    dsimp only at hid
    unfold xi at hmain_term
    linarith only [hid, hmain_term, hdq_terms, hdr_terms, h_aj_r_nn]
  -- Convert `-(1/2) * aj * normSq rj` to `-(1/(6K)) * Phi rj`
  have hPhi_contr : Phi hSpec.2.2.1 (tr.r (j + 1)) ≤ (1 - 1 / (6 * K)) * Phi hSpec.2.2.1 rj := by
    have hPhi_up : Phi hSpec.2.2.1 rj ≤ (1 / μ) * normSq rj := (Phi_bounds hSpec rj).2
    have h_mu_Phi : μ * Phi hSpec.2.2.1 rj ≤ normSq rj := by
      have := mul_le_mul_of_nonneg_left hPhi_up (le_of_lt hμ)
      rwa [← mul_assoc, mul_one_div_cancel (ne_of_gt hμ), one_mul] at this
    have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
    have h_drop2 : (1 / (6 * K)) * Phi hSpec.2.2.1 rj ≤ (1 / 2) * aj * normSq rj := by
      have h1 : 1 / (6 * K) = (1 / 2) * (1 / (3 * L)) * μ := by
        rw [hL_eq]; field_simp [ne_of_gt hμ, ne_of_gt hK_pos]; norm_num
      rw [h1]
      have h2 : (1 / 2) * (1 / (3 * L)) * μ * Phi hSpec.2.2.1 rj ≤ (1 / 2) * aj * (μ * Phi hSpec.2.2.1 rj) := by
        have hPhi_nn : 0 ≤ Phi hSpec.2.2.1 rj :=
          le_trans (mul_nonneg (one_div_nonneg.mpr (le_of_lt hL)) (normSq_nonneg _)) (Phi_bounds hSpec rj).1
        have h_le : (1 / 2) * (1 / (3 * L)) ≤ (1 / 2) * aj := by linarith only [ha_low]
        have h1 : (1 / 2) * (1 / (3 * L)) * μ * Phi hSpec.2.2.1 rj ≤ ((1 / 2) * aj) * μ * Phi hSpec.2.2.1 rj :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le (le_of_lt hμ)) hPhi_nn
        linarith only [h1]
      have h3 : (1 / 2) * aj * (μ * Phi hSpec.2.2.1 rj) ≤ (1 / 2) * aj * normSq rj :=
        mul_le_mul_of_nonneg_left h_mu_Phi (mul_nonneg (by norm_num) (le_of_lt ha_pos))
      exact le_trans h2 h3
    linarith only [hPhi_drop, h_drop2]
  have hr_next_le : norm (tr.r (j + 1)) ≤ Real.sqrt K * norm rj := by
    have h1 : (1 / L) * normSq (tr.r (j + 1)) ≤ Phi hSpec.2.2.1 (tr.r (j + 1)) := (Phi_bounds hSpec _).1
    have h2 : Phi hSpec.2.2.1 rj ≤ (1 / μ) * normSq rj := (Phi_bounds hSpec rj).2
    have h1γ : 1 - 1 / (6 * K) ≤ 1 := by
      have : 0 < 1 / (6 * K) := by positivity
      linarith only [this]
    have hPhi_nn : 0 ≤ Phi hSpec.2.2.1 rj := le_trans (by positivity) (Phi_bounds hSpec rj).1
    have h3 : (1 / L) * normSq (tr.r (j + 1)) ≤ (1 / μ) * normSq rj :=
      calc (1 / L) * normSq (tr.r (j + 1)) ≤ Phi hSpec.2.2.1 (tr.r (j + 1)) := h1
        _ ≤ (1 - 1 / (6 * K)) * Phi hSpec.2.2.1 rj := hPhi_contr
        _ ≤ 1 * Phi hSpec.2.2.1 rj := mul_le_mul_of_nonneg_right h1γ hPhi_nn
        _ = Phi hSpec.2.2.1 rj := one_mul _
        _ ≤ (1 / μ) * normSq rj := h2
    have hsq : norm (tr.r (j + 1)) ^ 2 ≤ (Real.sqrt K * norm rj) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt hK_pos), norm_sq, norm_sq]
      have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hL)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hL), one_mul] at h4
      have hL_eq : L * (1 / μ) = K := by dsimp [K]; ring
      rw [← mul_assoc, hL_eq] at h4
      exact h4
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact ⟨hPhi_contr, hr_next_le, hdr_le⟩

/-- **Lemma B**: Exact `δq_j` cancellation in `ξ_{j+1}` (`|ξ_{j+1}| ≤ 32 (j+1) K^2 γ_n ≤ 1/8`). -/
lemma lemmaB_xi_bound {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hj_lt : j + 1 ≤ k_star) (hrj : tr.r j ≠ 0) (hrnext : tr.r (j + 1) ≠ 0)
    (hInv : StepInv hSpec tr j) :
    |xi tr (j + 1)| ≤ 40 * ((j + 1 : ℕ) : ℝ) * (L / μ) ^ 2 * gamma_n ∧
    |xi tr (j + 1)| ≤ 1 / 8 ∧
    norm (tr.dp j) ≤ 8 * (L / μ) * u * norm (tr.r (j + 1)) := by
  have hμ : 0 < μ := hSpec.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hgn_pos : 0 < gamma_n := lt_of_lt_of_le hu_pos hu_le
  have hA := lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hB := deltaBeta_bounds hSpec tr hu_pos hu_le k_star hk_ge hgn_small j
  have hE := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hp_b := p_norm_bounds hSpec tr hInv
  have hp_le_sK : norm (tr.p j) ≤ Real.sqrt (2 * K) * norm (tr.r j) := by
    have hsq : norm (tr.p j) ^ 2 ≤ (Real.sqrt (2 * K) * norm (tr.r j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq (tr.r j)]; exact hp_b.2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hrj_sq_pos : 0 < normSq (tr.r j) := normSq_pos_of_ne_zero hrj
  have hrnext_sq_pos : 0 < normSq (tr.r (j + 1)) := normSq_pos_of_ne_zero hrnext
  have h_s2K_le : Real.sqrt (2 * K) ≤ 2 * K := by
    have hsq : Real.sqrt (2 * K) ^ 2 ≤ (2 * K) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith only [hK]
    exact le_of_sq_le_sq hsq (by positivity)
  have h_sK_le : Real.sqrt K ≤ K := by
    have hsq : Real.sqrt K ^ 2 ≤ K ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith only [hK]
    exact le_of_sq_le_sq hsq (by positivity)
  -- Bound `norm (tr.dp j) ≤ 8 * K * u * norm (tr.r (j+1))`
  have hbp : |tr.beta j| * norm (tr.p j) ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r (j + 1)) := by
    have h_b : tr.beta j = (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (1 + deltaBeta tr j) :=
      beta_eq_mul_one_add_deltaBeta tr j (ne_of_gt hrj_sq_pos) hrnext hB.1
    have h1db : 0 ≤ 1 + deltaBeta tr j := by linarith only [(abs_le.mp hB.2.2).1]
    have h1db_u : 1 + deltaBeta tr j ≤ 101 / 100 := by linarith only [(abs_le.mp hB.2.2).2]
    have hb_nn : 0 ≤ tr.beta j := by
      rw [h_b]; exact mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) h1db
    rw [abs_of_nonneg hb_nn, h_b]
    have h_rn : normSq (tr.r (j + 1)) = norm (tr.r (j + 1)) * norm (tr.r (j + 1)) := by
      rw [← norm_sq, sq]
    have h_rj : normSq (tr.r j) = norm (tr.r j) * norm (tr.r j) := by
      rw [← norm_sq, sq]
    have h_rj_pos : 0 < norm (tr.r j) := norm_pos_of_ne_zero hrj
    have h_ratio : (normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j) ≤
        Real.sqrt 2 * K * norm (tr.r (j + 1)) := by
      have h_eq : (normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j) =
          (norm (tr.r (j + 1)) / norm (tr.r j)) * (norm (tr.p j) / norm (tr.r j)) * norm (tr.r (j + 1)) := by
        rw [h_rn, h_rj]; field_simp [ne_of_gt h_rj_pos]
      rw [h_eq]
      have hr_rat : norm (tr.r (j + 1)) / norm (tr.r j) ≤ Real.sqrt K := by
        rw [div_le_iff₀ h_rj_pos]; exact hE.2.1
      have hp_rat : norm (tr.p j) / norm (tr.r j) ≤ Real.sqrt (2 * K) := by
        rw [div_le_iff₀ h_rj_pos]; exact hp_le_sK
      have h_prod : Real.sqrt K * Real.sqrt (2 * K) = Real.sqrt 2 * K := by
        rw [← Real.sqrt_mul (le_of_lt hK_pos), show K * (2 * K) = 2 * K ^ 2 by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hK_pos)]
      calc (norm (tr.r (j + 1)) / norm (tr.r j)) * (norm (tr.p j) / norm (tr.r j)) * norm (tr.r (j + 1))
          ≤ (Real.sqrt K * Real.sqrt (2 * K)) * norm (tr.r (j + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              exact mul_le_mul hr_rat hp_rat (div_nonneg (norm_nonneg _) (le_of_lt h_rj_pos)) (Real.sqrt_nonneg _)
        _ = Real.sqrt 2 * K * norm (tr.r (j + 1)) := by rw [h_prod]
    calc (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (1 + deltaBeta tr j) * norm (tr.p j)
        = (1 + deltaBeta tr j) * ((normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j)) := by ring
      _ ≤ (101 / 100 : ℝ) * (Real.sqrt 2 * K * norm (tr.r (j + 1))) :=
          mul_le_mul h1db_u h_ratio (mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) (norm_nonneg _)) (by norm_num)
      _ = (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r (j + 1)) := by ring
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have hdp_le : norm (tr.dp j) ≤ 8 * K * u * norm (tr.r (j + 1)) := by
    have h1 := tr.dp_bound j hrnext
    have h2 : norm (tr.r (j + 1)) + |tr.beta j| * norm (tr.p j) ≤ (8 / 3 : ℝ) * K * norm (tr.r (j + 1)) := by
      have hrn_nn : 0 ≤ norm (tr.r (j + 1)) := norm_nonneg _
      have hK_r : norm (tr.r (j + 1)) ≤ K * norm (tr.r (j + 1)) := by nlinarith only [hK, hrn_nn]
      nlinarith only [hbp, hs2_le, hK_r, hK, hrn_nn]
    calc norm (tr.dp j) ≤ 3 * u * (norm (tr.r (j + 1)) + |tr.beta j| * norm (tr.p j)) := h1
      _ ≤ 3 * u * ((8 / 3 : ℝ) * K * norm (tr.r (j + 1))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * K * u * norm (tr.r (j + 1)) := by ring
  -- Bound `|dot (tr.dr j) (tr.p j)| / normSq (tr.r j) ≤ 24 * K^2 * u`
  have hdrp_le : |dot (tr.dr j) (tr.p j)| / normSq (tr.r j) ≤ 24 * K ^ 2 * u := by
    rw [div_le_iff₀ hrj_sq_pos, ← norm_sq (tr.r j)]
    have h1 : |dot (tr.dr j) (tr.p j)| ≤ norm (tr.dr j) * norm (tr.p j) := abs_dot_le _ _
    have h2 : norm (tr.dr j) * norm (tr.p j) ≤ (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) * (Real.sqrt (2 * K) * norm (tr.r j)) :=
      mul_le_mul hE.2.2 hp_le_sK (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (Real.sqrt_nonneg _)) (le_of_lt hu_pos)) (norm_nonneg _))
    have h3 : (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) * (Real.sqrt (2 * K) * norm (tr.r j)) =
        24 * K ^ 2 * u * norm (tr.r j) ^ 2 := by
      calc (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) * (Real.sqrt (2 * K) * norm (tr.r j))
          = 12 * K * (Real.sqrt (2 * K) ^ 2) * u * norm (tr.r j) ^ 2 := by ring
        _ = 12 * K * (2 * K) * u * norm (tr.r j) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 24 * K ^ 2 * u * norm (tr.r j) ^ 2 := by ring
    exact le_trans h1 (le_trans h2 (le_of_eq h3))
  have hrdp_le : |dot (tr.r (j + 1)) (tr.dp j)| / normSq (tr.r (j + 1)) ≤ 8 * K * u := by
    rw [div_le_iff₀ hrnext_sq_pos, ← norm_sq (tr.r (j + 1))]
    calc |dot (tr.r (j + 1)) (tr.dp j)| ≤ norm (tr.r (j + 1)) * norm (tr.dp j) := abs_dot_le _ _
      _ ≤ norm (tr.r (j + 1)) * (8 * K * u * norm (tr.r (j + 1))) :=
          mul_le_mul_of_nonneg_left hdp_le (norm_nonneg _)
      _ = 8 * K * u * norm (tr.r (j + 1)) ^ 2 := by ring
  -- Combine via `lemmaB_xi_next`
  have hxi_eq : xi tr (j + 1) = (1 + deltaBeta tr j) * (xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j)) +
      dot (tr.r (j + 1)) (tr.dp j) / normSq (tr.r (j + 1)) :=
    lemmaB_xi_next tr j (ne_of_gt hrj_sq_pos) hrnext (ne_of_gt hA.1) hA.2.1 hB.1
  have hdb_le : 1 + deltaBeta tr j ≤ 1 + 4 * gamma_n := by linarith only [(abs_le.mp hB.2.1).2]
  have hdb_nn : 0 ≤ 1 + deltaBeta tr j := by linarith only [(abs_le.mp hB.2.2).1]
  have h_abs_xi : |xi tr (j + 1)| ≤ (1 + 4 * gamma_n) * (|xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u) + 8 * K * u := by
    rw [hxi_eq]
    have ha1 := abs_add_le ((1 + deltaBeta tr j) * (xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j)))
      (dot (tr.r (j + 1)) (tr.dp j) / normSq (tr.r (j + 1)))
    have ha2 : |(1 + deltaBeta tr j) * (xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j))| =
        (1 + deltaBeta tr j) * |xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j)| := by
      rw [abs_mul, abs_of_nonneg hdb_nn]
    have ha3 := abs_add_le (xi tr j - deltaAlpha tr j) (dot (tr.dr j) (tr.p j) / normSq (tr.r j))
    have ha4 := abs_sub (xi tr j) (deltaAlpha tr j)
    have h_inner : |xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j)| ≤
        |xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u := by
      have h_drp : |dot (tr.dr j) (tr.p j) / normSq (tr.r j)| ≤ 24 * K ^ 2 * u := by
        rw [abs_div, abs_of_pos hrj_sq_pos]; exact hdrp_le
      linarith only [ha3, ha4, hA.2.2.1, h_drp]
    have h_rdp : |dot (tr.r (j + 1)) (tr.dp j) / normSq (tr.r (j + 1))| ≤ 8 * K * u := by
      rw [abs_div, abs_of_pos hrnext_sq_pos]; exact hrdp_le
    have h_mul : (1 + deltaBeta tr j) * |xi tr j - deltaAlpha tr j + dot (tr.dr j) (tr.p j) / normSq (tr.r j)| ≤
        (1 + 4 * gamma_n) * (|xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u) :=
      mul_le_mul hdb_le h_inner (abs_nonneg _) (by positivity)
    linarith only [ha1, ha2, h_mul, h_rdp]
  -- Unroll: `4 * gamma_n * (40 * j * K^2 * gamma_n) ≤ K^2 * gamma_n`
  have hgn_step : 4 * gamma_n * (40 * (j : ℝ) * K ^ 2 * gamma_n) ≤ K ^ 2 * gamma_n := by
    have hj_k : (j : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast (Nat.le_of_lt hj_lt)
    have h1 : 160 * (j : ℝ) * gamma_n ≤ 1 := by
      have hk_pos : 0 < (k_star : ℝ) := by linarith only [hk_ge, hK_pos]
      have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
      have h_gn : gamma_n ≤ 1 / (3000 * (k_star : ℝ)) := by
        have hk2 : (k_star : ℝ) ≤ (k_star : ℝ) ^ 2 := by
          have : 1 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
          nlinarith only [this]
        have : 3000 * (k_star : ℝ) ≤ 3000 * K ^ 3 * (k_star : ℝ) ^ 2 := by nlinarith only [hK3, hk2, hk_pos]
        exact le_trans hgn_small (one_div_le_one_div_of_le (by positivity) this)
      rw [le_div_iff₀ (by positivity)] at h_gn
      nlinarith only [h_gn, hj_k, hgn_pos]
    have hK2_gn : 0 ≤ K ^ 2 * gamma_n := by positivity
    calc 4 * gamma_n * (40 * (j : ℝ) * K ^ 2 * gamma_n) = (160 * (j : ℝ) * gamma_n) * (K ^ 2 * gamma_n) := by ring
      _ ≤ 1 * (K ^ 2 * gamma_n) := mul_le_mul_of_nonneg_right h1 hK2_gn
      _ = K ^ 2 * gamma_n := one_mul _
  have h_xi_next : |xi tr (j + 1)| ≤ 40 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * gamma_n := by
    have h1 : (1 + 4 * gamma_n) * ((2 * K + 3) * gamma_n + 24 * K ^ 2 * u) + 8 * K * u ≤ 39 * K ^ 2 * gamma_n := by
      have h_in : (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ 29 * K ^ 2 * gamma_n := by
        have hK2 : K ≤ K ^ 2 := by nlinarith only [hK]
        have h1K2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
        nlinarith only [hK2, h1K2, hu_le, hgn_pos]
      have h4g : 4 * gamma_n ≤ 1 / 100 := by
        have hk1 : 1 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
        have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
        have hk2 : 1 ≤ (k_star : ℝ) ^ 2 := one_le_pow₀ hk1
        have hgn_u : gamma_n ≤ 1 / 3000 :=
          le_trans hgn_small (one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hK3, hk2]))
        linarith only [hgn_u]
      have h_8ku : 8 * K * u ≤ 8 * K ^ 2 * gamma_n := by
        have hK2 : K ≤ K ^ 2 := by nlinarith only [hK]
        nlinarith only [hK2, hu_le, hu_pos, hgn_pos]
      have h_mul : (1 + 4 * gamma_n) * ((2 * K + 3) * gamma_n + 24 * K ^ 2 * u) ≤ (101 / 100 : ℝ) * (29 * K ^ 2 * gamma_n) :=
        mul_le_mul (by linarith only [h4g]) h_in (by positivity) (by positivity)
      have hK2gn : 0 ≤ K ^ 2 * gamma_n := by positivity
      nlinarith only [h_mul, h_8ku, hK2gn]
    have h_j1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [h_j1]
    have h_xi_j := hInv.xi_le
    have h_mul_j : (1 + 4 * gamma_n) * |xi tr j| ≤ 40 * (j : ℝ) * K ^ 2 * gamma_n + K ^ 2 * gamma_n := by
      have h2 := mul_le_mul_of_nonneg_left h_xi_j (by positivity : 0 ≤ 1 + 4 * gamma_n)
      linarith only [h2, hgn_step]
    nlinarith only [h_abs_xi, h_mul_j, h1]
  have h_xi_eighth : |xi tr (j + 1)| ≤ 1 / 8 := by
    have hj1_k : ((j + 1 : ℕ) : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hj_lt
    have hk_pos : 0 < (k_star : ℝ) := by linarith only [hk_ge, hK_pos]
    have h_gn : gamma_n ≤ 1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2) := hgn_small
    have h_b : 40 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * gamma_n ≤ 40 * (k_star : ℝ) * K ^ 2 * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj1_k (by norm_num)) (by positivity))
        h_gn (by positivity) (by positivity)
    have h_simp : 40 * (k_star : ℝ) * K ^ 2 * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      have hk1 : 1 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
      have h1 : K ^ 2 * (k_star : ℝ) ≤ K ^ 3 * (k_star : ℝ) ^ 2 := by
        calc K ^ 2 * (k_star : ℝ) = (K ^ 2 * (k_star : ℝ)) * (1 * 1) := by ring
          _ ≤ (K ^ 2 * (k_star : ℝ)) * (K * (k_star : ℝ)) := by
              apply mul_le_mul_of_nonneg_left (mul_le_mul hK hk1 zero_le_one (by positivity)) (by positivity)
          _ = K ^ 3 * (k_star : ℝ) ^ 2 := by ring
      nlinarith only [h1]
    exact le_trans h_xi_next (le_trans h_b h_simp)
  exact ⟨h_xi_next, h_xi_eighth, hdp_le⟩

/-- **Lemma D**: Direction `M`-norm bound `dot (p (j+1)) (M (p (j+1))) ≤ 2 * L * normSq (r (j+1))`. -/
lemma lemmaD_pM_bound {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hrj : tr.r j ≠ 0) (hrnext : tr.r (j + 1) ≠ 0)
    (h_psi_q : |psi tr (j + 1)| ≤ L / 4)
    (h_dp_le : norm (tr.dp j) ≤ 8 * (L / μ) * u * norm (tr.r (j + 1))) :
    dot (tr.p (j + 1)) (matVec M (tr.p (j + 1))) ≤ 2 * L * normSq (tr.r (j + 1)) := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hB := deltaBeta_bounds hSpec tr hu_pos hu_le k_star hk_ge hgn_small j
  have h_8Ku : 8 * K * u ≤ 1 / 100 := by
    have hk2 : 64 * K ^ 2 ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk_ge, hK]
    have hK3 : 0 ≤ 3000 * K ^ 3 := by positivity
    have hu_b : u ≤ 1 / (192000 * K ^ 5) := le_trans hu_le (le_trans hgn_small (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk2, hK3])))
    have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
    have : 192000 * K ≤ 192000 * K ^ 5 := by nlinarith only [hK, hK4]
    have hu_b1 : u ≤ 1 / (192000 * K) := le_trans hu_b (one_div_le_one_div_of_le (by positivity) this)
    rw [le_div_iff₀ (by positivity)] at hu_b1
    nlinarith only [hu_b1, hu_pos, hK]
  set pnext := tr.p (j + 1)
  set rnext := tr.r (j + 1)
  set pM := Real.sqrt (dot pnext (matVec M pnext))
  have hpM_sq : pM ^ 2 = dot pnext (matVec M pnext) :=
    Real.sq_sqrt (le_trans (mul_nonneg (le_of_lt hμ) (normSq_nonneg _)) (hSpec.2.2.2 pnext).1)
  have hpM_nn : 0 ≤ pM := Real.sqrt_nonneg _
  have h_cs_M : ∀ v : Vec n, |dot v (matVec M pnext)| ≤ Real.sqrt L * norm v * pM := by
    intro v
    have h_mat : norm (matVec M pnext) ≤ Real.sqrt L * pM := by
      have hsc := spectral_coords hSpec.2.2.1 pnext
      have hsq : norm (matVec M pnext) ^ 2 ≤ (Real.sqrt L * pM) ^ 2 := by
        rw [norm_sq, mul_pow, Real.sq_sqrt (le_of_lt hL), hpM_sq, hsc.2.2, hsc.2.1, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        have heig := eigenvalue_bounds hSpec i
        have heig_nn : 0 ≤ (isSymm_isHermitian hSpec.2.2.1).eigenvalues i := le_trans (le_of_lt hμ) heig.1
        have hc_sq : 0 ≤ (inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl pnext)) ^ 2 := sq_nonneg _
        have h_term : ((isSymm_isHermitian hSpec.2.2.1).eigenvalues i * inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl pnext)) ^ 2 =
            ((isSymm_isHermitian hSpec.2.2.1).eigenvalues i) * ((isSymm_isHermitian hSpec.2.2.1).eigenvalues i * inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl pnext) ^ 2) := by ring
        dsimp only
        rw [h_term]
        exact mul_le_mul_of_nonneg_right heig.2 (mul_nonneg heig_nn hc_sq)
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) hpM_nn)
    calc |dot v (matVec M pnext)| ≤ norm v * norm (matVec M pnext) := abs_dot_le _ _
      _ ≤ norm v * (Real.sqrt L * pM) := mul_le_mul_of_nonneg_left h_mat (norm_nonneg _)
      _ = Real.sqrt L * norm v * pM := by ring
  have hp_exp : dot pnext (matVec M pnext) =
      dot rnext (matVec M pnext) + tr.beta j * dot (tr.p j) (matVec M pnext) + dot (tr.dp j) (matVec M pnext) := by
    dsimp [pnext]; rw [tr.p_step j hrnext, dot_add_left, dot_add_left, dot_smul_left]
  have hrj_sq_ne : normSq (tr.r j) ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hrj)
  have h_beta_term : |tr.beta j * dot (tr.p j) (matVec M pnext)| ≤ (101 / 100 : ℝ) * |psi tr (j + 1)| * normSq rnext := by
    have hb_eq := beta_eq_mul_one_add_deltaBeta tr j hrj_sq_ne hrnext hB.1
    have hpsi_eq : psi tr (j + 1) = dot pnext (matVec M (tr.p j)) / normSq (tr.r j) := by
      dsimp only [pnext]; unfold psi; simp
    have hdot_symm : dot (tr.p j) (matVec M pnext) = psi tr (j + 1) * normSq (tr.r j) := by
      rw [dot_matVec_symm hSpec.2.2.1, dot_comm (matVec M (tr.p j)) pnext, hpsi_eq]
      field_simp [hrj_sq_ne]
    have hprod_eq : tr.beta j * dot (tr.p j) (matVec M pnext) = (1 + deltaBeta tr j) * psi tr (j + 1) * normSq rnext := by
      rw [hb_eq, hdot_symm]
      field_simp [hrj_sq_ne]
      ring
    rw [hprod_eq, abs_mul, abs_mul, abs_of_nonneg (normSq_nonneg _)]
    have h1db : |1 + deltaBeta tr j| ≤ 101 / 100 := by
      rw [abs_le]; constructor <;> linarith only [(abs_le.mp hB.2.2).1, (abs_le.mp hB.2.2).2]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1db (abs_nonneg _)) (normSq_nonneg _)
  -- Quadratic inequality: `pM^2 ≤ (101/100) * √L * norm rnext * pM + (101/100) * (L/4) * normSq rnext`
  have h_quad : pM ^ 2 ≤ (101 / 100 : ℝ) * Real.sqrt L * norm rnext * pM + (101 / 100 : ℝ) * (L / 4) * normSq rnext := by
    have ht1 : dot rnext (matVec M pnext) ≤ Real.sqrt L * norm rnext * pM :=
      le_trans (le_abs_self _) (h_cs_M rnext)
    have ht2 : tr.beta j * dot (tr.p j) (matVec M pnext) ≤ (101 / 100 : ℝ) * (L / 4) * normSq rnext := by
      have h1 := le_trans (le_abs_self _) h_beta_term
      have h2 : (101 / 100 : ℝ) * |psi tr (j + 1)| * normSq rnext ≤ (101 / 100 : ℝ) * (L / 4) * normSq rnext :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_psi_q (by norm_num)) (normSq_nonneg _)
      linarith only [h1, h2]
    have ht3 : dot (tr.dp j) (matVec M pnext) ≤ (1 / 100 : ℝ) * Real.sqrt L * norm rnext * pM := by
      have h1 := le_trans (le_abs_self _) (h_cs_M (tr.dp j))
      have h2 : Real.sqrt L * norm (tr.dp j) * pM ≤ Real.sqrt L * ((1 / 100 : ℝ) * norm rnext) * pM := by
        apply mul_le_mul_of_nonneg_right _ hpM_nn
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
        calc norm (tr.dp j) ≤ 8 * K * u * norm rnext := h_dp_le
          _ ≤ (1 / 100 : ℝ) * norm rnext := mul_le_mul_of_nonneg_right h_8Ku (norm_nonneg _)
      linarith only [h1, h2]
    linarith only [hpM_sq, hp_exp, ht1, ht2, ht3]
  -- Show `pM ≤ √(2L) * norm rnext`
  have hpM_le : pM ≤ Real.sqrt (2 * L) * norm rnext := by
    by_contra hlt
    push_neg at hlt
    have hs2 : (141 / 100 : ℝ) ≤ Real.sqrt 2 := by
      have : (141 / 100 : ℝ) ^ 2 ≤ Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq this (Real.sqrt_nonneg _)
    have hs2L : Real.sqrt (2 * L) = Real.sqrt 2 * Real.sqrt L := Real.sqrt_mul (by norm_num) L
    have h_mul : Real.sqrt (2 * L) * norm rnext * ((101 / 100 : ℝ) * Real.sqrt L * norm rnext) <
        pM * ((101 / 100 : ℝ) * Real.sqrt L * norm rnext) := by
      -- Strict if `0 < norm rnext`, which holds since `hrnext : rnext ≠ 0`!
      have hr_pos : 0 < norm rnext := norm_pos_of_ne_zero hrnext
      have hL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL
      exact mul_lt_mul_of_pos_right hlt (by positivity)
    have hpM_sq_gt : (Real.sqrt (2 * L) * norm rnext) ^ 2 < pM ^ 2 := by
      exact pow_lt_pow_left₀ hlt (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by norm_num)
    -- Wait: `(101/100) * √L * norm rnext * pM + (101/100)*(L/4)*normSq rnext < pM^2` whenever `pM > √(2L) * norm rnext`:
    -- Because `pM^2 - (101/100) * √L * norm rnext * pM` is increasing for `pM > √(2L) * norm rnext ≥ 1.41 * √L * norm rnext > 0.505 * √L * norm rnext`!
    have h_inc : (Real.sqrt (2 * L) * norm rnext) ^ 2 - (101 / 100 : ℝ) * Real.sqrt L * norm rnext * (Real.sqrt (2 * L) * norm rnext) <
        pM ^ 2 - (101 / 100 : ℝ) * Real.sqrt L * norm rnext * pM := by
      have h1 : (pM - Real.sqrt (2 * L) * norm rnext) * (pM + Real.sqrt (2 * L) * norm rnext - (101 / 100 : ℝ) * Real.sqrt L * norm rnext) > 0 := by
        have h_pos1 : 0 < pM - Real.sqrt (2 * L) * norm rnext := by linarith only [hlt]
        have h_pos2 : 0 < pM + Real.sqrt (2 * L) * norm rnext - (101 / 100 : ℝ) * Real.sqrt L * norm rnext := by
          have hL_nn : 0 ≤ Real.sqrt L * norm rnext := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
          have h141 : (141 / 100 : ℝ) * Real.sqrt L * norm rnext ≤ Real.sqrt (2 * L) * norm rnext := by
            rw [hs2L]; nlinarith only [hs2, hL_nn]
          linarith only [hlt, h141, hL_nn]
        exact mul_pos h_pos1 h_pos2
      nlinarith only [h1]
    have h_at_bound : (Real.sqrt (2 * L) * norm rnext) ^ 2 - (101 / 100 : ℝ) * Real.sqrt L * norm rnext * (Real.sqrt (2 * L) * norm rnext) ≥
        (101 / 100 : ℝ) * (L / 4) * normSq rnext := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq, hs2L]
      have h1 : Real.sqrt L * norm rnext * (Real.sqrt 2 * Real.sqrt L * norm rnext) =
          Real.sqrt 2 * L * normSq rnext := by
        rw [← norm_sq rnext]
        calc Real.sqrt L * norm rnext * (Real.sqrt 2 * Real.sqrt L * norm rnext)
            = Real.sqrt 2 * (Real.sqrt L ^ 2) * norm rnext ^ 2 := by ring
          _ = Real.sqrt 2 * L * norm rnext ^ 2 := by rw [Real.sq_sqrt (le_of_lt hL)]
      have hs2_up : Real.sqrt 2 ≤ 142 / 100 := by
        have : Real.sqrt 2 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq this (by norm_num)
      have hL_rn : 0 ≤ L * norm rnext ^ 2 := mul_nonneg (le_of_lt hL) (sq_nonneg _)
      rw [← norm_sq rnext] at h1 ⊢
      nlinarith only [h1, hs2_up, hL_rn]
    linarith only [h_quad, h_inc, h_at_bound]
  calc dot pnext (matVec M pnext) = pM ^ 2 := hpM_sq.symm
    _ ≤ (Real.sqrt (2 * L) * norm rnext) ^ 2 := pow_le_pow_left₀ hpM_nn hpM_le 2
    _ = 2 * L * normSq rnext := by rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq]

/-- **Iterate-norm bootstrap**: `norm (tr.x j) ≤ (3 / μ) * norm c` from `StepInv`. -/
lemma x_norm_bootstrap {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    {j : ℕ} (hInv : StepInv hSpec tr j) :
    norm (tr.x j) ≤ (3 / μ) * norm c := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  -- `M x_j = c - r_j + g_j` => `x_j = Minv (c + g_j) - Minv (r_j)`
  have hx_eq : tr.x j = sub (Minv hSpec.2.2.1 (add c (gap tr j))) (Minv hSpec.2.2.1 (tr.r j)) := by
    have hM_x : matVec M (tr.x j) = sub (add c (gap tr j)) (tr.r j) := by
      unfold gap; ext i; unfold add sub; ring
    have h_sub_inv : Minv hSpec.2.2.1 (sub (add c (gap tr j)) (tr.r j)) =
        sub (Minv hSpec.2.2.1 (add c (gap tr j))) (Minv hSpec.2.2.1 (tr.r j)) := by
      have hs : ∀ a b : Vec n, sub a b = add a (smul (-1) b) := fun a b => by
        ext i; unfold sub add smul; ring
      rw [hs, Minv_add, Minv_smul]; ext i; unfold sub add smul; ring
    rw [← Minv_matVec hSpec (tr.x j), hM_x, h_sub_inv]
  have h1 : norm (Minv hSpec.2.2.1 (add c (gap tr j))) ≤ (3 / (2 * μ)) * norm c := by
    calc norm (Minv hSpec.2.2.1 (add c (gap tr j)))
        ≤ (1 / μ) * norm (add c (gap tr j)) := norm_Minv_le hSpec _
      _ ≤ (1 / μ) * (norm c + norm (gap tr j)) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (one_div_nonneg.mpr (le_of_lt hμ))
      _ ≤ (1 / μ) * (norm c + (1 / 2) * norm c) := by
          apply mul_le_mul_of_nonneg_left (by linarith only [hInv.gap_half]) (one_div_nonneg.mpr (le_of_lt hμ))
      _ = (3 / (2 * μ)) * norm c := by ring
  have h2 : norm (Minv hSpec.2.2.1 (tr.r j)) ≤ (1 / μ) * norm c := by
    have hPhi_j : Phi hSpec.2.2.1 (tr.r j) ≤ Phi hSpec.2.2.1 c := by
      have h1γ : (1 - 1 / (6 * K)) ^ j ≤ 1 := by
        apply pow_le_one₀
        · have : 1 / (6 * K) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
          linarith only [this]
        · have : 0 < 1 / (6 * K) := by positivity
          linarith only [this]
      have hPhi_c_nn : 0 ≤ Phi hSpec.2.2.1 c :=
        le_trans (mul_nonneg (one_div_nonneg.mpr (le_of_lt hL)) (normSq_nonneg _)) (Phi_bounds hSpec c).1
      exact le_trans hInv.phi_le (by nlinarith only [h1γ, hPhi_c_nn])
    have h_low : μ * norm (Minv hSpec.2.2.1 (tr.r j)) ^ 2 ≤ Phi hSpec.2.2.1 (tr.r j) := by
      have hM := (hSpec.2.2.2 (Minv hSpec.2.2.1 (tr.r j))).1
      have heq : dot (Minv hSpec.2.2.1 (tr.r j)) (matVec M (Minv hSpec.2.2.1 (tr.r j))) = Phi hSpec.2.2.1 (tr.r j) := by
        unfold Phi; rw [matVec_Minv hSpec, dot_comm]
      rw [norm_sq, ← heq]; exact hM
    have h_up : Phi hSpec.2.2.1 c ≤ (1 / μ) * norm c ^ 2 := by
      rw [norm_sq]; exact (Phi_bounds hSpec c).2
    have hsq : norm (Minv hSpec.2.2.1 (tr.r j)) ^ 2 ≤ ((1 / μ) * norm c) ^ 2 := by
      have h3 : μ * norm (Minv hSpec.2.2.1 (tr.r j)) ^ 2 ≤ (1 / μ) * norm c ^ 2 :=
        le_trans h_low (le_trans hPhi_j h_up)
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / μ)
      rw [← mul_assoc, one_div_mul_cancel (ne_of_gt hμ), one_mul] at h4
      nlinarith only [h4]
    exact le_of_sq_le_sq hsq (mul_nonneg (one_div_nonneg.mpr (le_of_lt hμ)) (norm_nonneg _))
  calc norm (tr.x j) = norm (sub (Minv hSpec.2.2.1 (add c (gap tr j))) (Minv hSpec.2.2.1 (tr.r j))) := by rw [hx_eq]
    _ ≤ norm (Minv hSpec.2.2.1 (add c (gap tr j))) + norm (Minv hSpec.2.2.1 (tr.r j)) := norm_sub_le _ _
    _ ≤ (3 / (2 * μ)) * norm c + (1 / μ) * norm c := add_le_add h1 h2
    _ ≤ (3 / μ) * norm c := by
        have hnc : 0 ≤ norm c := norm_nonneg _
        have h_le : 3 / (2 * μ) + 1 / μ ≤ 3 / μ := by
          rw [show (1 : ℝ) / μ = 2 / (2 * μ) by ring, ← add_div, div_le_div_iff₀ (by positivity) hμ]
          linarith only [hμ]
        nlinarith only [h_le, hnc]

/-- **Gap step bound**: proves `gap_sum_le` and `gap_half` at `j + 1`. -/
lemma gap_step_bound {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hj_lt : j + 1 ≤ k_star) (hrj : tr.r j ≠ 0) (hInv : StepInv hSpec tr j) :
    norm (gap tr (j + 1)) ≤
      ((2 * Real.sqrt 2 * (L / μ) / μ * eps + 19 * (L / μ) ^ 2 * u) *
        (∑ i ∈ Finset.range (j + 1), (Real.sqrt (1 - 1 / (6 * (L / μ)))) ^ i) +
        9 * ((j + 1 : ℕ) : ℝ) * (L / μ) * u) * norm c ∧
    norm (gap tr (j + 1)) ≤ (1 / 2) * norm c := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hA := lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hE := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hp_b := p_norm_bounds hSpec tr hInv
  have hp_le_sK : norm (tr.p j) ≤ Real.sqrt (2 * K) * norm (tr.r j) := by
    have hsq : norm (tr.p j) ^ 2 ≤ (Real.sqrt (2 * K) * norm (tr.r j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq (tr.r j)]; exact hp_b.2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  set q := Real.sqrt (1 - 1 / (6 * K))
  have h1γ_nn : 0 ≤ 1 - 1 / (6 * K) := by
    have : 1 / (6 * K) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
    linarith only [this]
  have hrj_q : norm (tr.r j) ≤ Real.sqrt K * q ^ j * norm c := by
    have h1 : (1 / L) * normSq (tr.r j) ≤ Phi hSpec.2.2.1 (tr.r j) := (Phi_bounds hSpec _).1
    have h2 : Phi hSpec.2.2.1 c ≤ (1 / μ) * normSq c := (Phi_bounds hSpec c).2
    have hpow_eq : (1 - 1 / (6 * K)) ^ j = (q ^ j) ^ 2 := by
      dsimp [q]; rw [← pow_mul, mul_comm j 2, pow_mul, Real.sq_sqrt h1γ_nn]
    have h3 : normSq (tr.r j) ≤ K * (q ^ j) ^ 2 * normSq c := by
      have h4 : (1 / L) * normSq (tr.r j) ≤ (q ^ j) ^ 2 * ((1 / μ) * normSq c) :=
        le_trans h1 (le_trans hInv.phi_le (by rw [hpow_eq]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)))
      have h5 := mul_le_mul_of_nonneg_left h4 (le_of_lt hL)
      rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hL), one_mul] at h5
      have hL_eq : L * (1 / μ) = K := by dsimp [K]; ring
      have h5' : normSq (tr.r j) ≤ (L * (1 / μ)) * (q ^ j) ^ 2 * normSq c := by linarith only [h5]
      rw [hL_eq] at h5'
      exact h5'
    have hsq : norm (tr.r j) ^ 2 ≤ (Real.sqrt K * q ^ j * norm c) ^ 2 := by
      rw [norm_sq, mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hK_pos), norm_sq]; exact h3
    exact le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) j)) (norm_nonneg _))
  have hrec := gap_step_identity tr j
  have h_s2K_sK : Real.sqrt K * Real.sqrt (2 * K) = Real.sqrt 2 * K := by
    rw [← Real.sqrt_mul (le_of_lt hK_pos), show K * (2 * K) = 2 * K ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hK_pos)]
  have h_adq : norm (smul (tr.alpha j) (tr.dq j)) ≤ (2 * Real.sqrt 2 * K / μ * eps) * q ^ j * norm c := by
    rw [norm_smul, abs_of_pos (lt_of_lt_of_le (by positivity) hA.2.2.2.2.1)]
    have ha_up2 : tr.alpha j ≤ 2 / μ := le_trans hA.2.2.2.2.2 (by rw [div_le_div_iff₀ (by positivity) hμ]; linarith only [hμ])
    calc tr.alpha j * norm (tr.dq j)
        ≤ (2 / μ) * (eps * (Real.sqrt (2 * K) * (Real.sqrt K * q ^ j * norm c))) := by
            apply mul_le_mul ha_up2 _ (norm_nonneg _) (by positivity)
            exact le_trans (tr.dq_bound j) (mul_le_mul_of_nonneg_left (le_trans hp_le_sK (mul_le_mul_of_nonneg_left hrj_q (Real.sqrt_nonneg _))) heps_nn)
      _ = (2 * (Real.sqrt K * Real.sqrt (2 * K)) / μ * eps) * q ^ j * norm c := by ring
      _ = (2 * Real.sqrt 2 * K / μ * eps) * q ^ j * norm c := by rw [h_s2K_sK]; ring
  -- Tighter `dr j` and `M dx_j` using `tr.alpha j ≤ 4 / (3 * μ)`
  have heps_mu : eps ≤ μ / 960 := by
    have h1 : 960 * K ≤ 120 * K * (k_star : ℝ) := by
      have hk8 : 8 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
      nlinarith only [hk8, hK_pos]
    have h2 : eps / μ ≤ 1 / (960 * K) := le_trans heps_small (one_div_le_one_div_of_le (by positivity) h1)
    have h3 : eps / μ ≤ 1 / 960 := le_trans h2 (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK]))
    rw [div_le_iff₀ hμ] at h3; linarith only [h3]
  have hs2_le : Real.sqrt 2 ≤ 3 / 2 := by
    have : Real.sqrt 2 ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have h_dr : norm (tr.dr j) ≤ (11 * K ^ 2 * u) * q ^ j * norm c := by
    have hq_norm : norm (tr.q j) ≤ (L + eps) * norm (tr.p j) := by
      rw [tr.q_def j]
      calc norm (add (matVec M (tr.p j)) (tr.dq j))
          ≤ norm (matVec M (tr.p j)) + norm (tr.dq j) := norm_add_le _ _
        _ ≤ L * norm (tr.p j) + eps * norm (tr.p j) := add_le_add (norm_matVec_le hSpec _) (tr.dq_bound j)
        _ = (L + eps) * norm (tr.p j) := by ring
    have h_a_Lp : tr.alpha j * (L + eps) ≤ (4 / 3) * K * (1 + 1 / 960) := by
      have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
      have hLeps : L + eps ≤ K * μ * (1 + 1 / 960) := by nlinarith only [hL_eq, heps_mu, hK, hμ]
      calc tr.alpha j * (L + eps) ≤ (4 / (3 * μ)) * (K * μ * (1 + 1 / 960)) :=
            mul_le_mul hA.2.2.2.2.2 hLeps (by linarith) (by positivity)
        _ = (4 / 3) * K * (1 + 1 / 960) := by field_simp [ne_of_gt hμ]
    have h_aq : |tr.alpha j| * norm (tr.q j) ≤ (4 / 3) * (1 + 1 / 960) * Real.sqrt 2 * K ^ 2 * q ^ j * norm c := by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) hA.2.2.2.2.1)]
      calc tr.alpha j * norm (tr.q j) ≤ (tr.alpha j * (L + eps)) * norm (tr.p j) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hq_norm (le_of_lt (lt_of_lt_of_le (by positivity) hA.2.2.2.2.1))
        _ ≤ ((4 / 3) * K * (1 + 1 / 960)) * (Real.sqrt (2 * K) * (Real.sqrt K * q ^ j * norm c)) :=
            mul_le_mul h_a_Lp (le_trans hp_le_sK (mul_le_mul_of_nonneg_left hrj_q (Real.sqrt_nonneg _))) (norm_nonneg _) (by positivity)
        _ = (4 / 3) * (1 + 1 / 960) * (Real.sqrt K * Real.sqrt (2 * K)) * K * q ^ j * norm c := by ring
        _ = (4 / 3) * (1 + 1 / 960) * Real.sqrt 2 * K ^ 2 * q ^ j * norm c := by rw [h_s2K_sK]; ring
    have hsK_le : Real.sqrt K ≤ K ^ 2 := by
      have h1 : Real.sqrt K ≤ K := by
        have hsq : Real.sqrt K ^ 2 ≤ K ^ 2 := by rw [Real.sq_sqrt (le_of_lt hK_pos)]; nlinarith only [hK]
        exact le_of_sq_le_sq hsq (by positivity)
      have hK2 : K ≤ K ^ 2 := by nlinarith only [hK]
      linarith only [h1, hK2]
    have hrj_k2 : norm (tr.r j) ≤ K ^ 2 * q ^ j * norm c :=
      le_trans hrj_q (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsK_le (pow_nonneg (Real.sqrt_nonneg _) j)) (norm_nonneg _))
    have hsum_r : norm (tr.r j) + |tr.alpha j| * norm (tr.q j) ≤ (11 / 3 : ℝ) * K ^ 2 * q ^ j * norm c := by
      have hnn : 0 ≤ K ^ 2 * q ^ j * norm c :=
        mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) (pow_nonneg (Real.sqrt_nonneg _) _)) (norm_nonneg _)
      have h1 : (4 / 3 : ℝ) * (1 + 1 / 960) * Real.sqrt 2 ≤ 8 / 3 := by nlinarith only [hs2_le]
      have h2 : (4 / 3 : ℝ) * (1 + 1 / 960) * Real.sqrt 2 * K ^ 2 * q ^ j * norm c ≤ (8 / 3 : ℝ) * K ^ 2 * q ^ j * norm c := by
        nlinarith only [h1, hnn]
      linarith only [hrj_k2, h_aq, h2]
    calc norm (tr.dr j) ≤ 3 * u * (norm (tr.r j) + |tr.alpha j| * norm (tr.q j)) := tr.dr_bound j
      _ ≤ 3 * u * ((11 / 3 : ℝ) * K ^ 2 * q ^ j * norm c) := mul_le_mul_of_nonneg_left hsum_r (by positivity)
      _ = (11 * K ^ 2 * u) * q ^ j * norm c := by ring
  have h_Mdx : norm (matVec M (tr.dx j)) ≤ 9 * K * u * norm c + (8 * K ^ 2 * u) * q ^ j * norm c := by
    have hx_b := x_norm_bootstrap hSpec tr hInv
    have hap_b : |tr.alpha j| * norm (tr.p j) ≤ (4 / (3 * μ)) * Real.sqrt 2 * K * q ^ j * norm c := by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) hA.2.2.2.2.1)]
      calc tr.alpha j * norm (tr.p j) ≤ (4 / (3 * μ)) * (Real.sqrt (2 * K) * (Real.sqrt K * q ^ j * norm c)) :=
            mul_le_mul hA.2.2.2.2.2 (le_trans hp_le_sK (mul_le_mul_of_nonneg_left hrj_q (Real.sqrt_nonneg _))) (norm_nonneg _) (by positivity)
        _ = (4 / (3 * μ)) * (Real.sqrt K * Real.sqrt (2 * K)) * q ^ j * norm c := by ring
        _ = (4 / (3 * μ)) * Real.sqrt 2 * K * q ^ j * norm c := by rw [h_s2K_sK]; ring
    have hdx_b : norm (tr.dx j) ≤ 3 * u * ((3 / μ) * norm c + (4 / (3 * μ)) * Real.sqrt 2 * K * q ^ j * norm c) :=
      le_trans (tr.dx_bound j) (mul_le_mul_of_nonneg_left (add_le_add hx_b hap_b) (by positivity))
    have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
    calc norm (matVec M (tr.dx j)) ≤ L * norm (tr.dx j) := norm_matVec_le hSpec _
      _ ≤ L * (3 * u * ((3 / μ) * norm c + (4 / (3 * μ)) * Real.sqrt 2 * K * q ^ j * norm c)) :=
            mul_le_mul_of_nonneg_left hdx_b (le_of_lt hL)
      _ = 9 * K * u * norm c + (4 * Real.sqrt 2 * K ^ 2 * u) * q ^ j * norm c := by
            rw [hL_eq]; field_simp [ne_of_gt hμ]; ring
      _ ≤ 9 * K * u * norm c + (8 * K ^ 2 * u) * q ^ j * norm c := by
            have hnn : 0 ≤ K ^ 2 * u * q ^ j * norm c :=
              mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) (le_of_lt hu_pos)) (pow_nonneg (Real.sqrt_nonneg _) _)) (norm_nonneg _)
            nlinarith only [hs2_le, hnn]
  have h_gap_next : norm (gap tr (j + 1)) ≤
      ((2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u) *
        (∑ i ∈ Finset.range (j + 1), q ^ i) + 9 * ((j + 1 : ℕ) : ℝ) * K * u) * norm c := by
    have h_tri : norm (gap tr (j + 1)) ≤
        norm (gap tr j) + norm (smul (tr.alpha j) (tr.dq j)) + norm (matVec M (tr.dx j)) + norm (tr.dr j) := by
      have hg_eq : gap tr (j + 1) = add (add (sub (gap tr j) (smul (tr.alpha j) (tr.dq j))) (matVec M (tr.dx j))) (tr.dr j) := hrec
      rw [hg_eq]
      have h1 := norm_add_le (add (sub (gap tr j) (smul (tr.alpha j) (tr.dq j))) (matVec M (tr.dx j))) (tr.dr j)
      have h2 := norm_add_le (sub (gap tr j) (smul (tr.alpha j) (tr.dq j))) (matVec M (tr.dx j))
      have h3 := norm_sub_le (gap tr j) (smul (tr.alpha j) (tr.dq j))
      linarith only [h1, h2, h3]
    rw [Finset.sum_range_succ]
    have h_j1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [h_j1]
    have h_prev := hInv.gap_sum_le
    dsimp [K, q] at h_prev h_adq h_dr h_Mdx ⊢
    linarith only [h_tri, h_prev, h_adq, h_dr, h_Mdx]
  have h_gap_half : norm (gap tr (j + 1)) ≤ (1 / 2) * norm c := by
    have hsum_le : ∑ i ∈ Finset.range (j + 1), q ^ i ≤ 12 * K := geom_half_sum_le K hK (j + 1)
    have h_close : norm (gap tr (j + 1)) ≤ ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * ((j + 1 : ℕ) : ℝ) * K) * u) * norm c := by
      have hs2_2 : 24 * Real.sqrt 2 ≤ 34 := by
        have hsq : (24 * Real.sqrt 2) ^ 2 ≤ 34 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq (by positivity)
      have h1 : (2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u) * (∑ i ∈ Finset.range (j + 1), q ^ i) ≤
          (34 * K ^ 2 / μ * eps + 246 * K ^ 3 * u) := by
        have h_mul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u)
        have h2 : (2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u) * (12 * K) =
            (24 * Real.sqrt 2) * (K ^ 2 / μ * eps) + 228 * K ^ 3 * u := by ring
        have h_k2_eps : 0 ≤ K ^ 2 / μ * eps := by positivity
        have h_k3_u : 0 ≤ K ^ 3 * u := by positivity
        have h_s2_eps : (24 * Real.sqrt 2) * (K ^ 2 / μ * eps) ≤ 34 * (K ^ 2 / μ * eps) :=
          mul_le_mul_of_nonneg_right hs2_2 h_k2_eps
        have h_eq34 : 34 * (K ^ 2 / μ * eps) = 34 * K ^ 2 / μ * eps := by ring
        nlinarith only [h_mul, h2, h_s2_eps, h_eq34, h_k3_u]
      have hnc : 0 ≤ norm c := norm_nonneg _
      nlinarith only [h_gap_next, h1, hnc]
    have hj1_k : ((j + 1 : ℕ) : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hj_lt
    have hk_pos : 0 < (k_star : ℝ) := by linarith only [hk_ge, hK_pos]
    have hk1 : 1 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
    have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
    have h_eps_b : (34 * K ^ 2 / μ) * eps ≤ 1 / 4 := by
      have h1 : 34 * K ^ 2 * (eps / μ) ≤ 34 * K ^ 2 * (1 / (120 * K * (k_star : ℝ))) :=
        mul_le_mul_of_nonneg_left heps_small (by positivity)
      have h2 : 34 * K ^ 2 * (1 / (120 * K * (k_star : ℝ))) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have : K ^ 2 ≤ K ^ 2 * (k_star : ℝ) := by nlinarith only [hk1, show 0 ≤ K ^ 2 by positivity]
        nlinarith only [hk_ge, hK, this]
      have h3 : (34 * K ^ 2 / μ) * eps = 34 * K ^ 2 * (eps / μ) := by ring
      linarith only [h1, h2, h3]
    have h_u_b : (246 * K ^ 3 + 9 * ((j + 1 : ℕ) : ℝ) * K) * u ≤ 1 / 4 := by
      have h1 : (246 * K ^ 3 + 9 * ((j + 1 : ℕ) : ℝ) * K) * u ≤ (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * gamma_n := by
        apply mul_le_mul _ hu_le (le_of_lt hu_pos) (by positivity)
        have hK_nn : 0 ≤ K := le_of_lt hK_pos
        nlinarith only [hj1_k, hK_nn]
      have h2 : (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * gamma_n ≤
          (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left hgn_small (by positivity)
      have h3 : (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) ≤ 1 / 4 := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have hk_nn : 0 ≤ (k_star : ℝ) := by positivity
        have hk2 : 1 ≤ (k_star : ℝ) ^ 2 := one_le_pow₀ hk1
        have h_a : K ^ 3 ≤ K ^ 3 * (k_star : ℝ) ^ 2 := by nlinarith only [hk2, hK3]
        have h_b : (k_star : ℝ) * K ≤ K ^ 3 * (k_star : ℝ) ^ 2 := by
          have hKsq : 1 ≤ K ^ 2 := one_le_pow₀ hK
          have hK2 : K ≤ K ^ 3 := by nlinarith only [hK, hKsq]
          have hk_k2 : (k_star : ℝ) ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk1]
          rw [mul_comm (K ^ 3)]
          exact mul_le_mul hk_k2 hK2 (le_of_lt hK_pos) (by positivity)
        have h_rhs_nn : 0 ≤ K ^ 3 * (k_star : ℝ) ^ 2 := by positivity
        nlinarith only [h_a, h_b, h_rhs_nn]
      linarith only [h1, h2, h3]
    have hnc : 0 ≤ norm c := norm_nonneg _
    nlinarith only [h_close, h_eps_b, h_u_b, hnc]
  exact ⟨h_gap_next, h_gap_half⟩

set_option maxHeartbeats 800000 in
/-- **Lemma C**: Factor-1 telescoping in `ψ_{j+1}` (both `j = 0` and `j ≥ 1`). -/
lemma lemmaC_psi_bound {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hj_lt : j + 1 ≤ k_star)
    (ht_nz : ∀ t ≤ j + 1, tr.r t ≠ 0)
    (hInv_all : ∀ t ≤ j, StepInv hSpec tr t) :
    |psi tr (j + 1)| ≤
      7 * ((j + 1 : ℕ) : ℝ) * (L / μ) ^ 2 * eps +
      300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * (L / μ) ^ 3 * gamma_n ∧
    |psi tr (j + 1)| ≤ L / 4 := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hK_le_K2 : K ≤ K ^ 2 := by nlinarith only [hK]
  have hK_le_K3 : K ≤ K ^ 3 := by nlinarith only [hK, hK2]
  have hK2_le_K3 : K ^ 2 ≤ K ^ 3 := by nlinarith only [hK, hK2]
  have hgn_pos : 0 < gamma_n := lt_of_lt_of_le hu_pos hu_le
  have hInv := hInv_all j (le_refl j)
  have hrj : tr.r j ≠ 0 := ht_nz j (Nat.le_succ j)
  have hrnext : tr.r (j + 1) ≠ 0 := ht_nz (j + 1) (le_refl (j + 1))
  have hrj_sq_pos : 0 < normSq (tr.r j) := normSq_pos_of_ne_zero hrj
  have hA := lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hB := deltaBeta_bounds hSpec tr hu_pos hu_le k_star hk_ge hgn_small j
  have hE := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hLemB := lemmaB_xi_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hj_lt hrj hrnext hInv
  have hp_b := p_norm_bounds hSpec tr hInv
  have hp_le_sK : norm (tr.p j) ≤ Real.sqrt (2 * K) * norm (tr.r j) := by
    have hsq : norm (tr.p j) ^ 2 ≤ (Real.sqrt (2 * K) * norm (tr.r j)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq (tr.r j)]; exact hp_b.2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hs2_up : Real.sqrt 2 ≤ 142 / 100 := by
    have : Real.sqrt 2 ^ 2 ≤ (142 / 100 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact le_of_sq_le_sq this (by norm_num)
  have hsK_le_K : Real.sqrt K ≤ K := by
    have : Real.sqrt K ^ 2 ≤ K ^ 2 := by rw [Real.sq_sqrt (le_of_lt hK_pos)]; exact hK_le_K2
    exact le_of_sq_le_sq this (by positivity)
  have h_s2K_sK : Real.sqrt K * Real.sqrt (2 * K) = Real.sqrt 2 * K := by
    rw [← Real.sqrt_mul (le_of_lt hK_pos), show K * (2 * K) = 2 * K ^ 2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (le_of_lt hK_pos)]
  -- Common bounds: `1 / alpha j ≤ 3 * L`, `norm (p (j+1)) ≤ 2.45 * K * norm (r (j+1))`, `norm (q j) ≤ (L + eps) * norm (p j)`
  have ha_inv : 1 / tr.alpha j ≤ 3 * L := by
    have ha_pos : 0 < tr.alpha j := lt_of_lt_of_le (by positivity) hA.2.2.2.2.1
    rw [div_le_iff₀ ha_pos]
    have h1 := mul_le_mul_of_nonneg_left hA.2.2.2.2.1 (by positivity : 0 ≤ 3 * L)
    have hL0 : 3 * L ≠ 0 := by positivity
    rw [mul_one_div_cancel hL0] at h1
    linarith only [h1]
  have hbp : |tr.beta j| * norm (tr.p j) ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r (j + 1)) := by
    have hb_eq := beta_eq_mul_one_add_deltaBeta tr j (ne_of_gt hrj_sq_pos) hrnext hB.1
    have h1db : 0 ≤ 1 + deltaBeta tr j := by linarith only [(abs_le.mp hB.2.2).1]
    have h1db_u : 1 + deltaBeta tr j ≤ 101 / 100 := by linarith only [(abs_le.mp hB.2.2).2]
    have hb_nn : 0 ≤ tr.beta j := by
      rw [hb_eq]; exact mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) h1db
    rw [abs_of_nonneg hb_nn, hb_eq]
    have h_rj_pos : 0 < norm (tr.r j) := norm_pos_of_ne_zero hrj
    have h_rn : normSq (tr.r (j + 1)) = norm (tr.r (j + 1)) * norm (tr.r (j + 1)) := by rw [← norm_sq, sq]
    have h_rj : normSq (tr.r j) = norm (tr.r j) * norm (tr.r j) := by rw [← norm_sq, sq]
    have h_rat : (normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j) ≤ Real.sqrt 2 * K * norm (tr.r (j + 1)) := by
      have h_eq : (normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j) =
          (norm (tr.r (j + 1)) / norm (tr.r j)) * (norm (tr.p j) / norm (tr.r j)) * norm (tr.r (j + 1)) := by
        rw [h_rn, h_rj]; field_simp [ne_of_gt h_rj_pos]
      rw [h_eq, ← h_s2K_sK]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul ((div_le_iff₀ h_rj_pos).mpr hE.2.1) ((div_le_iff₀ h_rj_pos).mpr hp_le_sK)
        (div_nonneg (norm_nonneg _) (le_of_lt h_rj_pos)) (Real.sqrt_nonneg _)
    calc (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (1 + deltaBeta tr j) * norm (tr.p j)
        = (1 + deltaBeta tr j) * ((normSq (tr.r (j + 1)) / normSq (tr.r j)) * norm (tr.p j)) := by ring
      _ ≤ (101 / 100 : ℝ) * (Real.sqrt 2 * K * norm (tr.r (j + 1))) :=
          mul_le_mul h1db_u h_rat (mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) (norm_nonneg _)) (by norm_num)
      _ = (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r (j + 1)) := by ring
  have h_8Ku : 8 * K * u ≤ 1 / 100 := by
    have hk2 : 64 * K ^ 2 ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hk_ge, hK]
    have hK3_nn : 0 ≤ 3000 * K ^ 3 := by positivity
    have hu_b : u ≤ 1 / (192000 * K ^ 5) := le_trans hu_le (le_trans hgn_small (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hk2, hK3_nn])))
    have hK4 : 1 ≤ K ^ 4 := one_le_pow₀ hK
    have hu_b1 : u ≤ 1 / (192000 * K) := le_trans hu_b (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK, hK4]))
    rw [le_div_iff₀ (by positivity)] at hu_b1
    nlinarith only [hu_b1, hu_pos, hK]
  have hpnext_le : norm (tr.p (j + 1)) ≤ (245 / 100 : ℝ) * K * norm (tr.r (j + 1)) := by
    rw [tr.p_step j hrnext]
    have h1 := norm_add_le (add (tr.r (j + 1)) (smul (tr.beta j) (tr.p j))) (tr.dp j)
    have h2 := norm_add_le (tr.r (j + 1)) (smul (tr.beta j) (tr.p j))
    rw [norm_smul] at h2
    have h_dp : norm (tr.dp j) ≤ (1 / 100 : ℝ) * norm (tr.r (j + 1)) :=
      le_trans hLemB.2.2 (mul_le_mul_of_nonneg_right h_8Ku (norm_nonneg _))
    have hrn_nn : 0 ≤ norm (tr.r (j + 1)) := norm_nonneg _
    have hKr : norm (tr.r (j + 1)) ≤ K * norm (tr.r (j + 1)) := by nlinarith only [hK, hrn_nn]
    nlinarith only [h1, h2, hbp, h_dp, hs2_up, hKr, hK, hrn_nn]
  have heps_mu : eps ≤ μ / 960 := by
    have h1 : 960 * K ≤ 120 * K * (k_star : ℝ) := by
      have hk8 : 8 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
      nlinarith only [hk8, hK_pos]
    have h2 : eps / μ ≤ 1 / (960 * K) := le_trans heps_small (one_div_le_one_div_of_le (by positivity) h1)
    have h3 : eps / μ ≤ 1 / 960 := le_trans h2 (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK]))
    rw [div_le_iff₀ hμ] at h3; linarith only [h3]
  have hdpq_bound : |dot (tr.dp j) (tr.q j)| / normSq (tr.r j) ≤ 12 * L * K ^ 3 * gamma_n := by
    have hq_norm : norm (tr.q j) ≤ (L + eps) * norm (tr.p j) := by
      rw [tr.q_def j]
      calc norm (add (matVec M (tr.p j)) (tr.dq j))
          ≤ norm (matVec M (tr.p j)) + norm (tr.dq j) := norm_add_le _ _
        _ ≤ L * norm (tr.p j) + eps * norm (tr.p j) := add_le_add (norm_matVec_le hSpec _) (tr.dq_bound j)
        _ = (L + eps) * norm (tr.p j) := by ring
    have hLeps : L + eps ≤ (961 / 960 : ℝ) * L := by linarith only [heps_mu, hSpec.2.1]
    have h_dp_q : norm (tr.dp j) * norm (tr.q j) ≤ 8 * (961 / 960 : ℝ) * Real.sqrt 2 * L * K ^ 2 * u * normSq (tr.r j) := by
      have h_lhs_nn : 0 ≤ 8 * K * u * (Real.sqrt K * norm (tr.r j)) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (le_of_lt hu_pos)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      calc norm (tr.dp j) * norm (tr.q j)
          ≤ (8 * K * u * (Real.sqrt K * norm (tr.r j))) * ((961 / 960 : ℝ) * L * (Real.sqrt (2 * K) * norm (tr.r j))) := by
              apply mul_le_mul (le_trans hLemB.2.2 (mul_le_mul_of_nonneg_left hE.2.1 (by positivity)))
                (le_trans hq_norm (mul_le_mul hLeps hp_le_sK (norm_nonneg _) (by positivity)))
                (norm_nonneg _) h_lhs_nn
        _ = 8 * (961 / 960 : ℝ) * (Real.sqrt K * Real.sqrt (2 * K)) * L * K * u * norm (tr.r j) ^ 2 := by ring
        _ = 8 * (961 / 960 : ℝ) * Real.sqrt 2 * L * K ^ 2 * u * normSq (tr.r j) := by rw [h_s2K_sK, norm_sq (tr.r j)]; ring
    rw [div_le_iff₀ hrj_sq_pos]
    have h1 : |dot (tr.dp j) (tr.q j)| ≤ norm (tr.dp j) * norm (tr.q j) := abs_dot_le _ _
    have hnn : 0 ≤ L * normSq (tr.r j) := mul_nonneg (le_of_lt hL) (normSq_nonneg _)
    have h_u_g : K ^ 2 * u ≤ K ^ 3 * gamma_n :=
      mul_le_mul hK2_le_K3 hu_le (le_of_lt hu_pos) (by positivity)
    calc |dot (tr.dp j) (tr.q j)| ≤ 8 * (961 / 960 : ℝ) * Real.sqrt 2 * L * K ^ 2 * u * normSq (tr.r j) := le_trans h1 h_dp_q
      _ ≤ 12 * L * K ^ 2 * u * normSq (tr.r j) := by
          have h12 : 8 * (961 / 960 : ℝ) * Real.sqrt 2 ≤ 12 := by nlinarith only [hs2_up]
          have hnn2 : 0 ≤ L * K ^ 2 * u * normSq (tr.r j) :=
            mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hL) (pow_nonneg (le_of_lt hK_pos) 2)) (le_of_lt hu_pos)) (normSq_nonneg _)
          nlinarith only [h12, hnn2]
      _ ≤ 12 * L * K ^ 3 * gamma_n * normSq (tr.r j) := by
          have hnn3 : 0 ≤ 12 * L * normSq (tr.r j) := mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hL)) (normSq_nonneg _)
          nlinarith only [h_u_g, hnn3]
  -- Step bound on `|psi tr (j + 1)|`: split `j = 0` vs `j ≥ 1`
  have hpsi_step : |psi tr (j + 1)| ≤
      (1 + 4 * gamma_n) * |psi tr j| + 6 * K ^ 2 * eps + 580 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
    have ha_pos : 0 < tr.alpha j := lt_of_lt_of_le (by positivity) hA.2.2.2.2.1
    have ha_ne : tr.alpha j ≠ 0 := ne_of_gt ha_pos
    have h_p1_dq : |dot (tr.p (j + 1)) (tr.dq j)| / normSq (tr.r j) ≤ (3.5 : ℝ) * K ^ 2 * eps := by
      rw [div_le_iff₀ hrj_sq_pos]
      have h1 : |dot (tr.p (j + 1)) (tr.dq j)| ≤ norm (tr.p (j + 1)) * norm (tr.dq j) := abs_dot_le _ _
      have h_p1_nn : 0 ≤ (245 / 100 : ℝ) * K * (Real.sqrt K * norm (tr.r j)) :=
        mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have h2 : norm (tr.p (j + 1)) * norm (tr.dq j) ≤
          ((245 / 100 : ℝ) * K * (Real.sqrt K * norm (tr.r j))) * (eps * (Real.sqrt (2 * K) * norm (tr.r j))) :=
        mul_le_mul (le_trans hpnext_le (mul_le_mul_of_nonneg_left hE.2.1 (by positivity)))
          (le_trans (tr.dq_bound j) (mul_le_mul_of_nonneg_left hp_le_sK heps_nn))
          (norm_nonneg _) h_p1_nn
      have h3 : ((245 / 100 : ℝ) * K * (Real.sqrt K * norm (tr.r j))) * (eps * (Real.sqrt (2 * K) * norm (tr.r j))) =
          (245 / 100 : ℝ) * Real.sqrt 2 * K ^ 2 * eps * normSq (tr.r j) := by
        rw [← norm_sq (tr.r j)]; calc _ = (245 / 100 : ℝ) * (Real.sqrt K * Real.sqrt (2 * K)) * K * eps * norm (tr.r j) ^ 2 := by ring
          _ = _ := by rw [h_s2K_sK]; ring
      have h4 : (245 / 100 : ℝ) * Real.sqrt 2 ≤ 3.5 := by nlinarith only [hs2_up]
      have hnn : 0 ≤ K ^ 2 * eps * normSq (tr.r j) :=
        mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) heps_nn) (normSq_nonneg _)
      nlinarith only [h1, h2, h3, h4, hnn]
    have h_r1_p0 : |dot (tr.r (j + 1)) (tr.p j)| / normSq (tr.r j) ≤ (|xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u) := by
      have hid_b := lemmaB_dot_r_next_p tr j (ne_of_gt hA.1) hA.2.1
      have h_drp : |dot (tr.dr j) (tr.p j)| ≤ 24 * K ^ 2 * u * normSq (tr.r j) := by
        rw [← norm_sq (tr.r j)]
        have hdr_lhs_nn : 0 ≤ 12 * K * Real.sqrt (2 * K) * u * norm (tr.r j) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (Real.sqrt_nonneg _)) (le_of_lt hu_pos)) (norm_nonneg _)
        calc |dot (tr.dr j) (tr.p j)| ≤ norm (tr.dr j) * norm (tr.p j) := abs_dot_le _ _
          _ ≤ (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) * (Real.sqrt (2 * K) * norm (tr.r j)) :=
              mul_le_mul hE.2.2 hp_le_sK (norm_nonneg _) hdr_lhs_nn
          _ = 12 * K * (Real.sqrt (2 * K) ^ 2) * u * norm (tr.r j) ^ 2 := by ring
          _ = 24 * K ^ 2 * u * norm (tr.r j) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
      rw [div_le_iff₀ hrj_sq_pos, hid_b]
      have ha1 := abs_add_le ((xi tr j - deltaAlpha tr j) * normSq (tr.r j)) (dot (tr.dr j) (tr.p j))
      rw [abs_mul, abs_of_pos hrj_sq_pos] at ha1
      have ha2 := abs_sub (xi tr j) (deltaAlpha tr j)
      have hda := hA.2.2.1
      unfold xi at ha1 ha2 ⊢
      nlinarith only [ha1, ha2, hda, h_drp, hrj_sq_pos]
    have h_r1_dr : |dot (tr.r (j + 1)) (tr.dr j)| / normSq (tr.r j) ≤ 24 * K ^ 3 * gamma_n := by
      rw [div_le_iff₀ hrj_sq_pos, ← norm_sq (tr.r j)]
      have h1 : |dot (tr.r (j + 1)) (tr.dr j)| ≤ norm (tr.r (j + 1)) * norm (tr.dr j) := abs_dot_le _ _
      have hr1_lhs_nn : 0 ≤ Real.sqrt K * norm (tr.r j) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have h2 : norm (tr.r (j + 1)) * norm (tr.dr j) ≤
          (Real.sqrt K * norm (tr.r j)) * (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) :=
        mul_le_mul hE.2.1 hE.2.2 (norm_nonneg _) hr1_lhs_nn
      have h3 : (Real.sqrt K * norm (tr.r j)) * (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) =
          12 * Real.sqrt 2 * K ^ 2 * u * norm (tr.r j) ^ 2 := by
        calc _ = 12 * (Real.sqrt K * Real.sqrt (2 * K)) * K * u * norm (tr.r j) ^ 2 := by ring
          _ = _ := by rw [h_s2K_sK]; ring
      have h4 : 12 * Real.sqrt 2 ≤ 24 := by nlinarith only [hs2_up]
      have hnn : 0 ≤ norm (tr.r j) ^ 2 := sq_nonneg _
      have h_ug : K ^ 2 * u ≤ K ^ 3 * gamma_n := mul_le_mul hK2_le_K3 hu_le (le_of_lt hu_pos) (by positivity)
      have hu_nn : 0 ≤ u := le_of_lt hu_pos
      have h_12_u : 12 * Real.sqrt 2 * (K ^ 2 * u * norm (tr.r j) ^ 2) ≤ 24 * (K ^ 2 * u * norm (tr.r j) ^ 2) :=
        mul_le_mul_of_nonneg_right h4 (mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) hu_nn) hnn)
      nlinarith only [h1, h2, h3, h_12_u, h_ug, hnn]
    cases j with
    | zero =>
      have hpsi_eq : psi tr 1 = dot (tr.p 1) (matVec M (tr.p 0)) / normSq (tr.r 0) := by unfold psi; simp
      have hC0 := lemmaC_j0_identity tr (ne_of_gt hrj_sq_pos) hrnext ha_ne hB.1
      rw [hpsi_eq, hC0]
      have h_db0 : |deltaBeta tr 0 * normSq (tr.r 1)| / normSq (tr.r 0) ≤ 4 * K ^ 3 * gamma_n := by
        rw [div_le_iff₀ hrj_sq_pos, abs_mul, abs_of_nonneg (normSq_nonneg _)]
        have hr1_sq : normSq (tr.r 1) ≤ K * normSq (tr.r 0) := by
          rw [← norm_sq, ← norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2
          rwa [mul_pow, Real.sq_sqrt (le_of_lt hK_pos)] at hsq
        have h1 : |deltaBeta tr 0| * normSq (tr.r 1) ≤ (4 * gamma_n) * (K * normSq (tr.r 0)) :=
          mul_le_mul hB.2.1 hr1_sq (normSq_nonneg _) (by positivity)
        have hnn : 0 ≤ gamma_n * normSq (tr.r 0) := by positivity
        nlinarith only [h1, hK_le_K3, hnn]
      have h_b0_r1p0 : |tr.beta 0 * dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0) ≤ 30 * K ^ 3 * gamma_n := by
        have hb_eq := beta_eq_mul_one_add_deltaBeta tr 0 (ne_of_gt hrj_sq_pos) hrnext hB.1
        have h1db : |1 + deltaBeta tr 0| ≤ 101 / 100 := by
          rw [abs_le]; constructor <;> linarith only [(abs_le.mp hB.2.2).1, (abs_le.mp hB.2.2).2]
        have hr1_sq : normSq (tr.r 1) ≤ K * normSq (tr.r 0) := by
          rw [← norm_sq, ← norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2
          rwa [mul_pow, Real.sq_sqrt (le_of_lt hK_pos)] at hsq
        have h_r1p0_0 : |dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0) ≤ 29 * K ^ 2 * gamma_n := by
          have hxi0 : xi tr 0 = 0 := by unfold xi; rw [tr.init_r, tr.init_p, dot_self, sub_self, zero_div]
          have h0 : |xi tr 0| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ 29 * K ^ 2 * gamma_n := by
            rw [hxi0, abs_zero, zero_add]
            nlinarith only [hK_le_K2, hK2, hu_le, hgn_pos]
          linarith only [h_r1_p0, h0]
        have h_div : normSq (tr.r 1) / normSq (tr.r 0) ≤ K := by
          rw [div_le_iff₀ hrj_sq_pos]; exact hr1_sq
        have h_prod : (normSq (tr.r 1) / normSq (tr.r 0)) * |1 + deltaBeta tr 0| *
            (|dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0)) ≤ K * (101 / 100) * (29 * K ^ 2 * gamma_n) := by
          exact mul_le_mul (mul_le_mul h_div h1db (abs_nonneg _) (by positivity)) h_r1p0_0
            (div_nonneg (abs_nonneg _) (le_of_lt hrj_sq_pos)) (by positivity)
        have h_eq : ((normSq (tr.r 1) / normSq (tr.r 0) * |1 + deltaBeta tr 0|) * |dot (tr.r 1) (tr.p 0)|) / normSq (tr.r 0) =
            (normSq (tr.r 1) / normSq (tr.r 0)) * |1 + deltaBeta tr 0| * (|dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0)) := by
          ring
        have hnn : 0 ≤ K ^ 3 * gamma_n := by positivity
        have h_c : K * (101 / 100 : ℝ) * (29 * K ^ 2 * gamma_n) ≤ 30 * K ^ 3 * gamma_n := by nlinarith only [hnn]
        calc |tr.beta 0 * dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0)
            = |normSq (tr.r 1) / normSq (tr.r 0) * (1 + deltaBeta tr 0) * dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0) := by
              rw [hb_eq]
          _ = ((normSq (tr.r 1) / normSq (tr.r 0) * |1 + deltaBeta tr 0|) * |dot (tr.r 1) (tr.p 0)|) / normSq (tr.r 0) := by
              rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (normSq_nonneg _), abs_of_pos hrj_sq_pos]
          _ = (normSq (tr.r 1) / normSq (tr.r 0)) * |1 + deltaBeta tr 0| * (|dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0)) := h_eq
          _ ≤ K * (101 / 100) * (29 * K ^ 2 * gamma_n) := h_prod
          _ ≤ 30 * K ^ 3 * gamma_n := h_c
      have h_b0_p0dr : |tr.beta 0 * dot (tr.p 0) (tr.dr 0)| / normSq (tr.r 0) ≤ 25 * K ^ 3 * gamma_n := by
        rw [div_le_iff₀ hrj_sq_pos, abs_mul]
        have h1 : |tr.beta 0| * |dot (tr.p 0) (tr.dr 0)| ≤ (|tr.beta 0| * norm (tr.p 0)) * norm (tr.dr 0) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (abs_dot_le _ _) (abs_nonneg _)
        have h2 : |tr.beta 0| * norm (tr.p 0) ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * (Real.sqrt K * norm (tr.r 0)) :=
          le_trans hbp (mul_le_mul_of_nonneg_left hE.2.1 (by positivity))
        have h_bp_nn : 0 ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * (Real.sqrt K * norm (tr.r 0)) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_of_lt hK_pos)) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        have h3 : (|tr.beta 0| * norm (tr.p 0)) * norm (tr.dr 0) ≤
            ((101 / 100 : ℝ) * Real.sqrt 2 * K * (Real.sqrt K * norm (tr.r 0))) *
            (12 * K * Real.sqrt (2 * K) * u * norm (tr.r 0)) :=
          mul_le_mul h2 hE.2.2 (norm_nonneg _) h_bp_nn
        have h4 : ((101 / 100 : ℝ) * Real.sqrt 2 * K * (Real.sqrt K * norm (tr.r 0))) *
            (12 * K * Real.sqrt (2 * K) * u * norm (tr.r 0)) =
            (101 / 100 : ℝ) * 12 * 2 * K ^ 3 * u * normSq (tr.r 0) := by
          rw [← norm_sq (tr.r 0)]
          calc _ = (101 / 100 : ℝ) * 12 * Real.sqrt 2 * (Real.sqrt K * Real.sqrt (2 * K)) * K ^ 2 * u * norm (tr.r 0) ^ 2 := by ring
            _ = (101 / 100 : ℝ) * 12 * (Real.sqrt 2 ^ 2) * K ^ 3 * u * norm (tr.r 0) ^ 2 := by rw [h_s2K_sK]; ring
            _ = (101 / 100 : ℝ) * 12 * 2 * K ^ 3 * u * norm (tr.r 0) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
        have hnn : 0 ≤ K ^ 3 * normSq (tr.r 0) := mul_nonneg (pow_nonneg (le_of_lt hK_pos) 3) (normSq_nonneg _)
        have h_u_nn : 0 ≤ u * (K ^ 3 * normSq (tr.r 0)) := mul_nonneg (le_of_lt hu_pos) hnn
        have h_24_25 : (101 / 100 : ℝ) * 12 * 2 * (u * (K ^ 3 * normSq (tr.r 0))) ≤ 25 * (u * (K ^ 3 * normSq (tr.r 0))) := by
          nlinarith only [h_u_nn]
        nlinarith only [h1, h3, h4, hu_le, hnn, h_24_25]
      have h_r1p0_0 : |dot (tr.r 1) (tr.p 0)| / normSq (tr.r 0) ≤ 29 * K ^ 3 * gamma_n := by
        have hxi0 : xi tr 0 = 0 := by unfold xi; rw [tr.init_r, tr.init_p, dot_self, sub_self, zero_div]
        have h0 : |xi tr 0| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ 29 * K ^ 2 * gamma_n := by
          rw [hxi0, abs_zero, zero_add]; nlinarith only [hK_le_K2, hK2, hu_le, hgn_pos]
        have hnn : 0 ≤ gamma_n := le_of_lt hgn_pos
        nlinarith only [h_r1_p0, h0, hK2_le_K3, hnn]
      -- Combine all terms for `j = 0`
      have h_num_a0 : |dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
          dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)| / normSq (tr.r 0) ≤ 112 * K ^ 3 * gamma_n := by
        have ha1 := abs_add_le (dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) + dot (tr.r 1) (tr.dr 0))
          (tr.beta 0 * dot (tr.p 0) (tr.dr 0))
        have ha2 := abs_add_le (dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0))
          (dot (tr.r 1) (tr.dr 0))
        have ha3 := abs_sub (dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1)) (tr.beta 0 * dot (tr.r 1) (tr.p 0))
        have ha4 := abs_add_le (dot (tr.r 1) (tr.p 0)) (deltaBeta tr 0 * normSq (tr.r 1))
        rw [div_le_iff₀ hrj_sq_pos]
        rw [div_le_iff₀ hrj_sq_pos] at h_r1p0_0 h_db0 h_b0_r1p0 h_r1_dr h_b0_p0dr
        nlinarith only [ha1, ha2, ha3, ha4, h_r1p0_0, h_db0, h_b0_r1p0, h_r1_dr, h_b0_p0dr]
      have h_div_a0 : |((dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
          dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0)| / normSq (tr.r 0) ≤
          336 * L * K ^ 3 * gamma_n := by
        rw [abs_div, abs_of_pos ha_pos, div_le_iff₀ hrj_sq_pos, div_le_iff₀ ha_pos]
        have h1 : |dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
            dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)| ≤ 112 * K ^ 3 * gamma_n * normSq (tr.r 0) := by
          rwa [← div_le_iff₀ hrj_sq_pos]
        have h2 : 112 * K ^ 3 * gamma_n * normSq (tr.r 0) ≤ (336 * L * K ^ 3 * gamma_n) * normSq (tr.r 0) * tr.alpha 0 := by
          have h3La : 1 ≤ 3 * L * tr.alpha 0 := by
            have := mul_le_mul_of_nonneg_left hA.2.2.2.2.1 (by positivity : 0 ≤ 3 * L)
            rwa [mul_one_div_cancel (by positivity : 3 * L ≠ 0)] at this
          have hnn : 0 ≤ 112 * K ^ 3 * gamma_n * normSq (tr.r 0) := by positivity
          calc 112 * K ^ 3 * gamma_n * normSq (tr.r 0)
              ≤ (3 * L * tr.alpha 0) * (112 * K ^ 3 * gamma_n * normSq (tr.r 0)) := by nlinarith only [h3La, hnn]
            _ = (336 * L * K ^ 3 * gamma_n) * normSq (tr.r 0) * tr.alpha 0 := by ring
        exact le_trans h1 h2
      have h_tri : |(-dot (tr.p 1) (tr.dq 0) +
          (dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
            dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0 +
          dot (tr.dp 0) (tr.q 0)) / normSq (tr.r 0)| ≤
          |dot (tr.p 1) (tr.dq 0)| / normSq (tr.r 0) +
          |(dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
            dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0| / normSq (tr.r 0) +
          |dot (tr.dp 0) (tr.q 0)| / normSq (tr.r 0) := by
        rw [abs_div, abs_of_pos hrj_sq_pos]
        have ha1 := abs_add_le (-dot (tr.p 1) (tr.dq 0) +
          (dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
            dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0) (dot (tr.dp 0) (tr.q 0))
        have ha2 := abs_add_le (-dot (tr.p 1) (tr.dq 0))
          ((dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
            dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0)
        rw [abs_neg] at ha2
        rw [div_le_iff₀ hrj_sq_pos]
        have h_eq : (|dot (tr.p 1) (tr.dq 0)| / normSq (tr.r 0) +
            |(dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
              dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0| / normSq (tr.r 0) +
            |dot (tr.dp 0) (tr.q 0)| / normSq (tr.r 0)) * normSq (tr.r 0) =
            |dot (tr.p 1) (tr.dq 0)| +
            |(dot (tr.r 1) (tr.p 0) + deltaBeta tr 0 * normSq (tr.r 1) - tr.beta 0 * dot (tr.r 1) (tr.p 0) +
              dot (tr.r 1) (tr.dr 0) + tr.beta 0 * dot (tr.p 0) (tr.dr 0)) / tr.alpha 0| +
            |dot (tr.dp 0) (tr.q 0)| := by field_simp [ne_of_gt hrj_sq_pos]
        linarith only [ha1, ha2, h_eq]
      have hnn_g : 0 ≤ L * K ^ 3 * gamma_n := by positivity
      have hnn_e : 0 ≤ K ^ 2 * eps := by positivity
      have hpsi0_nn : 0 ≤ (1 + 4 * gamma_n) * |psi tr 0| := by positivity
      simp only [zero_add]
      linarith only [h_tri, h_p1_dq, h_div_a0, hdpq_bound, hnn_g, hnn_e, hpsi0_nn]
    | succ m =>
      set j := m + 1
      have hj1 : 1 ≤ j := Nat.succ_le_succ (Nat.zero_le m)
      have hInv_prev := hInv_all m (Nat.le_succ m)
      have hrm : tr.r m ≠ 0 := ht_nz m (by omega)
      have hrm_sq_pos : 0 < normSq (tr.r m) := normSq_pos_of_ne_zero hrm
      have hAm := lemmaA_bounds hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrm hInv_prev
      have hBm := deltaBeta_bounds hSpec tr hu_pos hu_le k_star hk_ge hgn_small m
      have hEm := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrm hInv_prev
      have hLemBm := lemmaB_xi_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small (by omega) hrm hrj hInv_prev
      have hpm_b := p_norm_bounds hSpec tr hInv_prev
      have hpm_le_sK : norm (tr.p m) ≤ Real.sqrt (2 * K) * norm (tr.r m) := by
        have hsq : norm (tr.p m) ^ 2 ≤ (Real.sqrt (2 * K) * norm (tr.r m)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), norm_sq (tr.r m)]; exact hpm_b.2
        exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      have hbm_p : |tr.beta m| * norm (tr.p m) ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j) := by
        have hb_eq := beta_eq_mul_one_add_deltaBeta tr m (ne_of_gt hrm_sq_pos) hrj hBm.1
        have h1db : 0 ≤ 1 + deltaBeta tr m := by linarith only [(abs_le.mp hBm.2.2).1]
        have h1db_u : 1 + deltaBeta tr m ≤ 101 / 100 := by linarith only [(abs_le.mp hBm.2.2).2]
        have hb_nn : 0 ≤ tr.beta m := by rw [hb_eq]; exact mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) h1db
        rw [abs_of_nonneg hb_nn, hb_eq]
        have h_rm_pos : 0 < norm (tr.r m) := norm_pos_of_ne_zero hrm
        have h_rj : normSq (tr.r j) = norm (tr.r j) * norm (tr.r j) := by rw [← norm_sq, sq]
        have h_rm : normSq (tr.r m) = norm (tr.r m) * norm (tr.r m) := by rw [← norm_sq, sq]
        have h_rat : (normSq (tr.r j) / normSq (tr.r m)) * norm (tr.p m) ≤ Real.sqrt 2 * K * norm (tr.r j) := by
          have h_eq : (normSq (tr.r j) / normSq (tr.r m)) * norm (tr.p m) =
              (norm (tr.r j) / norm (tr.r m)) * (norm (tr.p m) / norm (tr.r m)) * norm (tr.r j) := by
            rw [h_rj, h_rm]; field_simp [ne_of_gt h_rm_pos]
          rw [h_eq, ← h_s2K_sK]
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          exact mul_le_mul ((div_le_iff₀ h_rm_pos).mpr hEm.2.1) ((div_le_iff₀ h_rm_pos).mpr hpm_le_sK)
            (div_nonneg (norm_nonneg _) (le_of_lt h_rm_pos)) (Real.sqrt_nonneg _)
        calc (normSq (tr.r j) / normSq (tr.r m)) * (1 + deltaBeta tr m) * norm (tr.p m)
            = (1 + deltaBeta tr m) * ((normSq (tr.r j) / normSq (tr.r m)) * norm (tr.p m)) := by ring
          _ ≤ (101 / 100 : ℝ) * (Real.sqrt 2 * K * norm (tr.r j)) :=
              mul_le_mul h1db_u h_rat (mul_nonneg (div_nonneg (normSq_nonneg _) (normSq_nonneg _)) (norm_nonneg _)) (by norm_num)
          _ = (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j) := by ring
      have hpsi_eq : psi tr (j + 1) = dot (tr.p (j + 1)) (matVec M (tr.p j)) / normSq (tr.r j) := by
        unfold psi; simp
      have hCg := lemmaC_gen_identity hSpec.2.2.1 tr j hj1 hrm hrj hrnext (ne_of_gt hA.1) hA.2.1 ha_ne hB.1
      have hj_sub : j - 1 = m := Nat.add_sub_cancel m 1
      rw [hj_sub] at hCg
      -- Bound each of the 9 terms divided by `normSq (tr.r j)`
      have ht1 : |tr.beta m * dot (tr.p j) (matVec M (tr.p m))| / normSq (tr.r j) ≤ (1 + 4 * gamma_n) * |psi tr j| := by
        have hb_eq := beta_eq_mul_one_add_deltaBeta tr m (ne_of_gt hrm_sq_pos) hrj hBm.1
        have hpsim : psi tr j = dot (tr.p j) (matVec M (tr.p m)) / normSq (tr.r m) := by
          unfold psi; simp [j]
        have h1db : |1 + deltaBeta tr m| ≤ 1 + 4 * gamma_n := by
          rw [abs_le]; constructor <;> linarith only [(abs_le.mp hBm.2.1).1, (abs_le.mp hBm.2.1).2, hgn_pos]
        have h_eq : tr.beta m * dot (tr.p j) (matVec M (tr.p m)) / normSq (tr.r j) =
            (1 + deltaBeta tr m) * psi tr j := by
          rw [hb_eq, hpsim]; field_simp [ne_of_gt hrj_sq_pos, ne_of_gt hrm_sq_pos]; ring
        rw [← abs_of_pos hrj_sq_pos, ← abs_div, h_eq, abs_mul]
        exact mul_le_mul_of_nonneg_right h1db (abs_nonneg _)
      have ht2 : |tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)| / normSq (tr.r j) ≤ 6 * K ^ 2 * eps := by
        have hbm_dq : |tr.beta m * dot (tr.dq j) (tr.p m)| / normSq (tr.r j) ≤ (2.5 : ℝ) * K ^ 2 * eps := by
          rw [div_le_iff₀ hrj_sq_pos, abs_mul]
          have h1 : |tr.beta m| * |dot (tr.dq j) (tr.p m)| ≤ (|tr.beta m| * norm (tr.p m)) * norm (tr.dq j) := by
            rw [mul_assoc, dot_comm]; exact mul_le_mul_of_nonneg_left (abs_dot_le _ _) (abs_nonneg _)
          have h_bp_nn : 0 ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_of_lt hK_pos)) (norm_nonneg _)
          have h2 : (|tr.beta m| * norm (tr.p m)) * norm (tr.dq j) ≤
              ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) * (eps * (Real.sqrt (2 * K) * norm (tr.r j))) :=
            mul_le_mul hbm_p (le_trans (tr.dq_bound j) (mul_le_mul_of_nonneg_left hp_le_sK heps_nn))
              (norm_nonneg _) h_bp_nn
          have h3 : ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) * (eps * (Real.sqrt (2 * K) * norm (tr.r j))) ≤
              (2.5 : ℝ) * K ^ 2 * eps * normSq (tr.r j) := by
            rw [← norm_sq (tr.r j)]
            have h_s : Real.sqrt (2 * K) ≤ (3 / 2 : ℝ) * K := by
              have hsq : Real.sqrt (2 * K) ^ 2 ≤ ((3 / 2 : ℝ) * K) ^ 2 := by
                rw [Real.sq_sqrt (by positivity)]; nlinarith only [hK, hK_le_K2]
              exact le_of_sq_le_sq hsq (by positivity)
            have h_c : (101 / 100 : ℝ) * Real.sqrt 2 * (3 / 2 : ℝ) ≤ 2.5 := by nlinarith only [hs2_up]
            have hnn : 0 ≤ K ^ 2 * eps * norm (tr.r j) ^ 2 :=
              mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) heps_nn) (sq_nonneg _)
            have h_b_nn : 0 ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j) :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_of_lt hK_pos)) (norm_nonneg _)
            calc _ = ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) * (eps * (Real.sqrt (2 * K) * norm (tr.r j))) := rfl
              _ ≤ ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) * (eps * ((3 / 2 : ℝ) * K * norm (tr.r j))) := by
                  apply mul_le_mul_of_nonneg_left _ h_b_nn
                  apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_s (norm_nonneg _)) heps_nn
              _ = ((101 / 100 : ℝ) * Real.sqrt 2 * (3 / 2 : ℝ)) * (K ^ 2 * eps * norm (tr.r j) ^ 2) := by ring
              _ ≤ 2.5 * (K ^ 2 * eps * norm (tr.r j) ^ 2) := mul_le_mul_of_nonneg_right h_c hnn
              _ = 2.5 * K ^ 2 * eps * norm (tr.r j) ^ 2 := by ring
          exact le_trans h1 (le_trans h2 h3)
        have ha_s := abs_sub (tr.beta m * dot (tr.dq j) (tr.p m)) (dot (tr.p (j + 1)) (tr.dq j))
        rw [div_le_iff₀ hrj_sq_pos]
        rw [div_le_iff₀ hrj_sq_pos] at hbm_dq h_p1_dq
        nlinarith only [ha_s, hbm_dq, h_p1_dq]
      -- Terms 3-8 inside `(... ) / tr.alpha j`, each multiplied by `3 * L`:
      have h_t3 : |dot (tr.r (j + 1)) (tr.p j)| / normSq (tr.r j) ≤ (40 * (j : ℝ) + 29) * K ^ 3 * gamma_n := by
        have h1 : |xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ (40 * (j : ℝ) + 29) * K ^ 2 * gamma_n := by
          have hxi := hInv.xi_le
          have h2K3 : (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ 29 * K ^ 2 * gamma_n := by
            nlinarith only [hK_le_K2, hK2, hu_le, hgn_pos]
          linarith only [hxi, h2K3]
        have hnn : 0 ≤ (40 * (j : ℝ) + 29) * gamma_n := by positivity
        calc |dot (tr.r (j + 1)) (tr.p j)| / normSq (tr.r j)
            ≤ |xi tr j| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u := h_r1_p0
          _ ≤ (40 * (j : ℝ) + 29) * K ^ 2 * gamma_n := h1
          _ ≤ (40 * (j : ℝ) + 29) * K ^ 3 * gamma_n := by nlinarith only [hK2_le_K3, hnn]
      have h_t4 : |tr.beta m * dot (tr.r j) (tr.p m)| / normSq (tr.r j) ≤ (41 * (j : ℝ)) * K ^ 3 * gamma_n := by
        have h_rm_pm : |dot (tr.r j) (tr.p m)| / normSq (tr.r m) ≤ (40 * (m : ℝ) + 29) * K ^ 2 * gamma_n := by
          have hid_bm := lemmaB_dot_r_next_p tr m (ne_of_gt hAm.1) hAm.2.1
          have h_drm : |dot (tr.dr m) (tr.p m)| ≤ 24 * K ^ 2 * u * normSq (tr.r m) := by
            rw [← norm_sq (tr.r m)]
            have hdrm_lhs_nn : 0 ≤ 12 * K * Real.sqrt (2 * K) * u * norm (tr.r m) :=
              mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hK_pos)) (Real.sqrt_nonneg _)) (le_of_lt hu_pos)) (norm_nonneg _)
            calc |dot (tr.dr m) (tr.p m)| ≤ norm (tr.dr m) * norm (tr.p m) := abs_dot_le _ _
              _ ≤ (12 * K * Real.sqrt (2 * K) * u * norm (tr.r m)) * (Real.sqrt (2 * K) * norm (tr.r m)) :=
                  mul_le_mul hEm.2.2 hpm_le_sK (norm_nonneg _) hdrm_lhs_nn
              _ = 12 * K * (Real.sqrt (2 * K) ^ 2) * u * norm (tr.r m) ^ 2 := by ring
              _ = 24 * K ^ 2 * u * norm (tr.r m) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; ring
          have h1 : |dot (tr.r j) (tr.p m)| / normSq (tr.r m) ≤ |xi tr m| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u := by
            rw [div_le_iff₀ hrm_sq_pos, hid_bm]
            have ha1 := abs_add_le ((xi tr m - deltaAlpha tr m) * normSq (tr.r m)) (dot (tr.dr m) (tr.p m))
            rw [abs_mul, abs_of_pos hrm_sq_pos] at ha1
            have ha2 := abs_sub (xi tr m) (deltaAlpha tr m)
            unfold xi at ha1 ha2 ⊢
            nlinarith only [ha1, ha2, hAm.2.2.1, h_drm, hrm_sq_pos]
          have h2 : |xi tr m| + (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ (40 * (m : ℝ) + 29) * K ^ 2 * gamma_n := by
            have hxim := hInv_prev.xi_le
            have h2K3 : (2 * K + 3) * gamma_n + 24 * K ^ 2 * u ≤ 29 * K ^ 2 * gamma_n := by
              nlinarith only [hK_le_K2, hK2, hu_le, hgn_pos]
            linarith only [hxim, h2K3]
          exact le_trans h1 h2
        have hb_eq := beta_eq_mul_one_add_deltaBeta tr m (ne_of_gt hrm_sq_pos) hrj hBm.1
        have h1db : |1 + deltaBeta tr m| ≤ 101 / 100 := by
          rw [abs_le]; constructor <;> linarith only [(abs_le.mp hBm.2.2).1, (abs_le.mp hBm.2.2).2]
        have h_eq : |tr.beta m * dot (tr.r j) (tr.p m)| / normSq (tr.r j) =
            |1 + deltaBeta tr m| * (|dot (tr.r j) (tr.p m)| / normSq (tr.r m)) := by
          rw [hb_eq, abs_mul, abs_mul, abs_div, abs_of_pos hrj_sq_pos, abs_of_pos hrm_sq_pos]
          field_simp [ne_of_gt hrj_sq_pos, ne_of_gt hrm_sq_pos]
        rw [h_eq]
        have h_jm : (j : ℝ) = (m : ℝ) + 1 := by dsimp [j]; push_cast; ring
        have h_num : (101 / 100 : ℝ) * (40 * (m : ℝ) + 29) ≤ 41 * (j : ℝ) := by
          rw [h_jm]; linarith only [show (0 : ℝ) ≤ m by exact_mod_cast Nat.zero_le m]
        have h_prod := mul_le_mul h1db h_rm_pm (div_nonneg (abs_nonneg _) (le_of_lt hrm_sq_pos)) (by norm_num)
        have hnn : 0 ≤ K ^ 2 * gamma_n := by positivity
        have h1 : (101 / 100 : ℝ) * ((40 * (m : ℝ) + 29) * K ^ 2 * gamma_n) ≤ (41 * (j : ℝ)) * K ^ 2 * gamma_n := by
          nlinarith only [h_num, hnn]
        have hnn2 : 0 ≤ 41 * (j : ℝ) * gamma_n := by positivity
        nlinarith only [h_prod, h1, hK2_le_K3, hnn2]
      have h_t5 : |((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| / normSq (tr.r j) ≤
          11 * K ^ 3 * gamma_n := by
        rw [div_le_iff₀ hrj_sq_pos, abs_mul, abs_of_nonneg (normSq_nonneg _)]
        have hr1_sq : normSq (tr.r (j + 1)) ≤ K * normSq (tr.r j) := by
          rw [← norm_sq, ← norm_sq]
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hE.2.1 2
          rwa [mul_pow, Real.sq_sqrt (le_of_lt hK_pos)] at hsq
        have h_prod_err : |(1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1| ≤ 11 * K * gamma_n := by
          have h1 : (1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1 =
              deltaBeta tr j + deltaAlpha tr j + deltaBeta tr j * deltaAlpha tr j := by ring
          rw [h1]
          have ha1 := abs_add_le (deltaBeta tr j + deltaAlpha tr j) (deltaBeta tr j * deltaAlpha tr j)
          have ha2 := abs_add_le (deltaBeta tr j) (deltaAlpha tr j)
          have hprod : |deltaBeta tr j * deltaAlpha tr j| ≤ (1 / 100 : ℝ) * |deltaAlpha tr j| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hB.2.2 (abs_nonneg _)
          have hda := hA.2.2.1
          have hdb := hB.2.1
          nlinarith only [ha1, ha2, hprod, hda, hdb, hK, hgn_pos]
        have h1 : |(1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1| * normSq (tr.r (j + 1)) ≤
            (11 * K * gamma_n) * (K * normSq (tr.r j)) :=
          mul_le_mul h_prod_err hr1_sq (normSq_nonneg _) (by positivity)
        have hnn : 0 ≤ gamma_n * normSq (tr.r j) := mul_nonneg (le_of_lt hgn_pos) (normSq_nonneg _)
        nlinarith only [h1, hK2_le_K3, hnn]
      have h_t7 : |tr.beta m * dot (tr.dr j) (tr.p m)| / normSq (tr.r j) ≤ 25 * K ^ 3 * gamma_n := by
        rw [div_le_iff₀ hrj_sq_pos, abs_mul]
        have h1 : |tr.beta m| * |dot (tr.dr j) (tr.p m)| ≤ (|tr.beta m| * norm (tr.p m)) * norm (tr.dr j) := by
          rw [mul_assoc, dot_comm]; exact mul_le_mul_of_nonneg_left (abs_dot_le _ _) (abs_nonneg _)
        have h_bp_nn : 0 ≤ (101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j) :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (le_of_lt hK_pos)) (norm_nonneg _)
        have h3 : (|tr.beta m| * norm (tr.p m)) * norm (tr.dr j) ≤
            ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) *
            (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) :=
          mul_le_mul hbm_p hE.2.2 (norm_nonneg _) h_bp_nn
        have h4 : ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) *
            (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) ≤
            25 * K ^ 3 * gamma_n * normSq (tr.r j) := by
          rw [← norm_sq (tr.r j)]
          have h_split : Real.sqrt (2 * K) = Real.sqrt 2 * Real.sqrt K := Real.sqrt_mul (by norm_num) K
          have h_eq : ((101 / 100 : ℝ) * Real.sqrt 2 * K * norm (tr.r j)) *
              (12 * K * Real.sqrt (2 * K) * u * norm (tr.r j)) =
              (101 / 100 : ℝ) * 12 * 2 * K ^ 2 * Real.sqrt K * u * norm (tr.r j) ^ 2 := by
            rw [h_split]
            calc _ = (101 / 100 : ℝ) * 12 * (Real.sqrt 2 ^ 2) * K ^ 2 * Real.sqrt K * u * norm (tr.r j) ^ 2 := by ring
              _ = (101 / 100 : ℝ) * 12 * 2 * K ^ 2 * Real.sqrt K * u * norm (tr.r j) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
          have hnn : 0 ≤ K ^ 2 * u * norm (tr.r j) ^ 2 :=
            mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 2) (le_of_lt hu_pos)) (sq_nonneg _)
          have h_sk_b : (101 / 100 : ℝ) * 12 * 2 * K ^ 2 * Real.sqrt K * u * norm (tr.r j) ^ 2 ≤
              25 * K ^ 3 * u * norm (tr.r j) ^ 2 := by
            calc (101 / 100 : ℝ) * 12 * 2 * K ^ 2 * Real.sqrt K * u * norm (tr.r j) ^ 2
                = ((101 / 100 : ℝ) * 12 * 2 * Real.sqrt K) * (K ^ 2 * u * norm (tr.r j) ^ 2) := by ring
              _ ≤ (25 * K) * (K ^ 2 * u * norm (tr.r j) ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hsK_le_K, hK]) hnn
              _ = 25 * K ^ 3 * u * norm (tr.r j) ^ 2 := by ring
          have h_ug_nn : 0 ≤ 25 * K ^ 3 * norm (tr.r j) ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hK_pos) 3)) (sq_nonneg _)
          nlinarith only [h_eq, h_sk_b, hu_le, h_ug_nn]
        exact le_trans h1 (le_trans h3 h4)
      have h_t8 : |dot (tr.r (j + 1)) (tr.dp m)| / normSq (tr.r j) ≤ 8 * K ^ 3 * gamma_n := by
        rw [div_le_iff₀ hrj_sq_pos, ← norm_sq (tr.r j)]
        have h1 : |dot (tr.r (j + 1)) (tr.dp m)| ≤ norm (tr.r (j + 1)) * norm (tr.dp m) := abs_dot_le _ _
        have hr1_lhs_nn : 0 ≤ Real.sqrt K * norm (tr.r j) := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
        have h2 : norm (tr.r (j + 1)) * norm (tr.dp m) ≤
            (Real.sqrt K * norm (tr.r j)) * (8 * K * u * norm (tr.r j)) :=
          mul_le_mul hE.2.1 hLemBm.2.2 (norm_nonneg _) hr1_lhs_nn
        have h3 : (Real.sqrt K * norm (tr.r j)) * (8 * K * u * norm (tr.r j)) =
            8 * K * Real.sqrt K * u * norm (tr.r j) ^ 2 := by ring
        have hnn : 0 ≤ K * u * norm (tr.r j) ^ 2 :=
          mul_nonneg (mul_nonneg (le_of_lt hK_pos) (le_of_lt hu_pos)) (sq_nonneg _)
        have h4 : 8 * K * Real.sqrt K * u * norm (tr.r j) ^ 2 ≤ 8 * K ^ 2 * u * norm (tr.r j) ^ 2 := by
          nlinarith only [hsK_le_K, hnn]
        have h_ug : K ^ 2 * u ≤ K ^ 3 * gamma_n :=
          mul_le_mul hK2_le_K3 hu_le (le_of_lt hu_pos) (by positivity)
        have hnn2 : 0 ≤ 8 * norm (tr.r j) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        nlinarith only [h1, h2, h3, h4, h_ug, hnn2]
      have h_div_aj : (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
            ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| +
            |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
            dot (tr.r (j + 1)) (tr.dp m)|) / tr.alpha j / normSq (tr.r j) ≤
          567 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
        have h_num1 : |dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
              ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| / normSq (tr.r j) ≤
            (81 * (j : ℝ) + 40) * K ^ 3 * gamma_n := by
          have ha1 := abs_add_le (dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m))
            (((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1)))
          have ha2 := abs_sub (dot (tr.r (j + 1)) (tr.p j)) (tr.beta m * dot (tr.r j) (tr.p m))
          rw [div_le_iff₀ hrj_sq_pos]
          rw [div_le_iff₀ hrj_sq_pos] at h_t3 h_t4 h_t5
          linarith only [ha1, ha2, h_t3, h_t4, h_t5]
        have h_num2 : |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
              dot (tr.r (j + 1)) (tr.dp m)| / normSq (tr.r j) ≤ 57 * K ^ 3 * gamma_n := by
          have ha1 := abs_sub (dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m))
            (dot (tr.r (j + 1)) (tr.dp m))
          have ha2 := abs_sub (dot (tr.r (j + 1)) (tr.dr j)) (tr.beta m * dot (tr.dr j) (tr.p m))
          rw [div_le_iff₀ hrj_sq_pos]
          rw [div_le_iff₀ hrj_sq_pos] at h_r1_dr h_t7 h_t8
          linarith only [ha1, ha2, h_r1_dr, h_t7, h_t8]
        have h_sum_num : (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
              ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| +
              |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
              dot (tr.r (j + 1)) (tr.dp m)|) ≤
            189 * ((j + 1 : ℕ) : ℝ) * K ^ 3 * gamma_n * normSq (tr.r j) := by
          rw [div_le_iff₀ hrj_sq_pos] at h_num1 h_num2
          have h_j1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          have hj_nn : 0 ≤ (j : ℝ) := by exact_mod_cast Nat.zero_le j
          have hnn : 0 ≤ K ^ 3 * gamma_n * normSq (tr.r j) :=
            mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hK_pos) 3) (le_of_lt hgn_pos)) (normSq_nonneg _)
          have h_coef : (81 * (j : ℝ) + 40) + 57 ≤ 189 * ((j + 1 : ℕ) : ℝ) := by
            rw [h_j1]; linarith only [hj_nn]
          nlinarith only [h_num1, h_num2, h_coef, hnn]
        rw [div_le_iff₀ hrj_sq_pos, div_le_iff₀ ha_pos]
        have h3La : 1 ≤ 3 * L * tr.alpha j := by
          have := mul_le_mul_of_nonneg_left hA.2.2.2.2.1 (by positivity : 0 ≤ 3 * L)
          rwa [mul_one_div_cancel (by positivity : 3 * L ≠ 0)] at this
        have hnn : 0 ≤ 189 * ((j + 1 : ℕ) : ℝ) * K ^ 3 * gamma_n * normSq (tr.r j) :=
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast Nat.zero_le (j + 1)))
            (pow_nonneg (le_of_lt hK_pos) 3)) (le_of_lt hgn_pos)) (normSq_nonneg _)
        calc (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| +
                |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)|)
            ≤ 189 * ((j + 1 : ℕ) : ℝ) * K ^ 3 * gamma_n * normSq (tr.r j) := h_sum_num
          _ ≤ (3 * L * tr.alpha j) * (189 * ((j + 1 : ℕ) : ℝ) * K ^ 3 * gamma_n * normSq (tr.r j)) := by
              nlinarith only [h3La, hnn]
          _ = 567 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n * normSq (tr.r j) * tr.alpha j := by ring
      -- Assemble all 9 terms from `hCg`
      rw [hpsi_eq, hCg, abs_div, abs_of_pos hrj_sq_pos]
      have h_tri : |tr.beta m * dot (tr.p j) (matVec M (tr.p m)) +
            (tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)) +
            (dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))) /
              tr.alpha j +
            (dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)) /
              tr.alpha j +
            dot (tr.dp j) (tr.q j)| / normSq (tr.r j) ≤
          |tr.beta m * dot (tr.p j) (matVec M (tr.p m))| / normSq (tr.r j) +
          |tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)| / normSq (tr.r j) +
          (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
              ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| +
            |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
              dot (tr.r (j + 1)) (tr.dp m)|) / tr.alpha j / normSq (tr.r j) +
          |dot (tr.dp j) (tr.q j)| / normSq (tr.r j) := by
        have ha1 := abs_add_le (tr.beta m * dot (tr.p j) (matVec M (tr.p m)) +
            (tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)) +
            (dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))) /
              tr.alpha j +
            (dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)) /
              tr.alpha j) (dot (tr.dp j) (tr.q j))
        have ha2 := abs_add_le (tr.beta m * dot (tr.p j) (matVec M (tr.p m)) +
            (tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)) +
            (dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))) /
              tr.alpha j)
          ((dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)) / tr.alpha j)
        have ha3 := abs_add_le (tr.beta m * dot (tr.p j) (matVec M (tr.p m)) +
            (tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)))
          ((dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))) /
              tr.alpha j)
        have ha4 := abs_add_le (tr.beta m * dot (tr.p j) (matVec M (tr.p m)))
          (tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j))
        rw [abs_div, abs_of_pos ha_pos] at ha2 ha3
        rw [div_le_iff₀ hrj_sq_pos]
        have h_eq : (|tr.beta m * dot (tr.p j) (matVec M (tr.p m))| / normSq (tr.r j) +
            |tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)| / normSq (tr.r j) +
            (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| +
              |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)|) / tr.alpha j / normSq (tr.r j) +
            |dot (tr.dp j) (tr.q j)| / normSq (tr.r j)) * normSq (tr.r j) =
            |tr.beta m * dot (tr.p j) (matVec M (tr.p m))| +
            |tr.beta m * dot (tr.dq j) (tr.p m) - dot (tr.p (j + 1)) (tr.dq j)| +
            (|dot (tr.r (j + 1)) (tr.p j) - tr.beta m * dot (tr.r j) (tr.p m) +
                ((1 + deltaBeta tr j) * (1 + deltaAlpha tr j) - 1) * normSq (tr.r (j + 1))| / tr.alpha j +
              |dot (tr.r (j + 1)) (tr.dr j) - tr.beta m * dot (tr.dr j) (tr.p m) -
                dot (tr.r (j + 1)) (tr.dp m)| / tr.alpha j) +
            |dot (tr.dp j) (tr.q j)| := by
          field_simp [ne_of_gt hrj_sq_pos, ha_ne]
        linarith only [ha1, ha2, ha3, ha4, h_eq]
      have hnn_g : 0 ≤ L * K ^ 3 * gamma_n := by positivity
      have h_12_le : 12 * L * K ^ 3 * gamma_n ≤ 13 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
        have hj1_r : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
        nlinarith only [hj1_r, hnn_g]
      linarith only [h_tri, ht1, ht2, h_div_aj, hdpq_bound, h_12_le]
  -- Unroll `hpsi_step` using `hInv.psi_le`
  have hpsi_le : |psi tr (j + 1)| ≤
      7 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * eps +
      300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
    have hk1 : 1 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
    have hk2 : 1 ≤ (k_star : ℝ) ^ 2 := one_le_pow₀ hk1
    have hj_k : (j : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast (le_trans (Nat.le_succ j) hj_lt)
    have hj1_k : ((j + 1 : ℕ) : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hj_lt
    have h4g_eps : 4 * gamma_n * (7 * (j : ℝ) * K ^ 2 * eps) ≤ 1 * K ^ 2 * eps := by
      have h1 : 28 * (j : ℝ) * gamma_n ≤ 1 := by
        have h_gn : gamma_n ≤ 1 / (3000 * (k_star : ℝ) ^ 2) :=
          le_trans hgn_small (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK3, hk2]))
        rw [le_div_iff₀ (by positivity)] at h_gn
        have h_jk : (j : ℝ) ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hj_k, hk1]
        nlinarith only [h_gn, h_jk, hgn_pos]
      have hnn : 0 ≤ K ^ 2 * eps := by positivity
      calc 4 * gamma_n * (7 * (j : ℝ) * K ^ 2 * eps) = (28 * (j : ℝ) * gamma_n) * (K ^ 2 * eps) := by ring
        _ ≤ 1 * (K ^ 2 * eps) := mul_le_mul_of_nonneg_right h1 hnn
        _ = 1 * K ^ 2 * eps := by ring
    have h4g_g : 4 * gamma_n * (300 * (j : ℝ) * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) ≤
        1 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
      have h1 : 1200 * (j : ℝ) * gamma_n ≤ 1 := by
        have h_gn : gamma_n ≤ 1 / (3000 * (k_star : ℝ) ^ 2) :=
          le_trans hgn_small (one_div_le_one_div_of_le (by positivity) (by nlinarith only [hK3, hk2]))
        rw [le_div_iff₀ (by positivity)] at h_gn
        have h_jk : (j : ℝ) ≤ (k_star : ℝ) ^ 2 := by nlinarith only [hj_k, hk1]
        nlinarith only [h_gn, h_jk, hgn_pos]
      have hnn : 0 ≤ ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n :=
        mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le (j + 1)) (le_of_lt hL))
          (pow_nonneg (le_of_lt hK_pos) 3)) (le_of_lt hgn_pos)
      calc 4 * gamma_n * (300 * (j : ℝ) * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n)
          = (1200 * (j : ℝ) * gamma_n) * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) := by ring
        _ ≤ 1 * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) := mul_le_mul_of_nonneg_right h1 hnn
        _ = 1 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by ring
    have h_step2 : (1 + 4 * gamma_n) * |psi tr j| ≤
        7 * (j : ℝ) * K ^ 2 * eps + 300 * (j : ℝ) * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n +
        1 * K ^ 2 * eps + 1 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
      have h1 := mul_le_mul_of_nonneg_left hInv.psi_le (by positivity : 0 ≤ 1 + 4 * gamma_n)
      linarith only [h1, h4g_eps, h4g_g]
    have h_j1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have h_j2 : ((j + 2 : ℕ) : ℝ) = (j : ℝ) + 2 := by push_cast; ring
    have hnn_g : 0 ≤ ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n :=
      mul_nonneg (mul_nonneg (mul_nonneg (by exact_mod_cast Nat.zero_le (j + 1)) (le_of_lt hL))
        (pow_nonneg (le_of_lt hK_pos) 3)) (le_of_lt hgn_pos)
    have h_coef_g : 300 * (j : ℝ) + 581 ≤ 300 * ((j + 2 : ℕ) : ℝ) := by
      rw [h_j2]; linarith
    have h_comb_g : (300 * (j : ℝ) + 581) * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) ≤
        300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
      calc (300 * (j : ℝ) + 581) * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n)
          ≤ (300 * ((j + 2 : ℕ) : ℝ)) * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) :=
            mul_le_mul_of_nonneg_right h_coef_g hnn_g
        _ = 300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by ring
    calc |psi tr (j + 1)|
        ≤ (1 + 4 * gamma_n) * |psi tr j| + 6 * K ^ 2 * eps + 580 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := hpsi_step
      _ ≤ (7 * (j : ℝ) * K ^ 2 * eps + 300 * (j : ℝ) * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n +
            1 * K ^ 2 * eps + 1 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) +
            6 * K ^ 2 * eps + 580 * ((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
          linarith only [h_step2]
      _ = 7 * ((j : ℝ) + 1) * K ^ 2 * eps + (300 * (j : ℝ) + 581) * (((j + 1 : ℕ) : ℝ) * L * K ^ 3 * gamma_n) := by ring
      _ ≤ 7 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * eps + 300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n := by
          rw [← h_j1]; linarith only [h_comb_g]
  have hpsi_q : |psi tr (j + 1)| ≤ L / 4 := by
    have hk8 : 8 ≤ (k_star : ℝ) := by linarith only [hk_ge, hK]
    have hk_pos : 0 < (k_star : ℝ) := by linarith only [hk8]
    have hj1_k : ((j + 1 : ℕ) : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast hj_lt
    have hj2_k : ((j + 2 : ℕ) : ℝ) ≤ (k_star : ℝ) + 1 := by
      have : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      linarith only [this, hj1_k]
    have hL_eq : L = K * μ := by dsimp [K]; rw [div_mul_cancel₀ _ (ne_of_gt hμ)]
    have h_eps_part : 7 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * eps ≤ (7 / 120 : ℝ) * L := by
      have h1 : 7 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * eps ≤ 7 * (k_star : ℝ) * K ^ 2 * (μ / (120 * K * (k_star : ℝ))) := by
        have h_em : eps ≤ μ / (120 * K * (k_star : ℝ)) := by
          have := mul_le_mul_of_nonneg_left heps_small (le_of_lt hμ)
          rwa [mul_div_cancel₀ _ (ne_of_gt hμ), mul_one_div] at this
        have hnn : 0 ≤ 7 * K ^ 2 * eps := mul_nonneg (by positivity) heps_nn
        calc 7 * ((j + 1 : ℕ) : ℝ) * K ^ 2 * eps
            ≤ 7 * (k_star : ℝ) * K ^ 2 * eps := by nlinarith only [hj1_k, hnn]
          _ ≤ 7 * (k_star : ℝ) * K ^ 2 * (μ / (120 * K * (k_star : ℝ))) :=
              mul_le_mul_of_nonneg_left h_em (by positivity)
      have h2 : 7 * (k_star : ℝ) * K ^ 2 * (μ / (120 * K * (k_star : ℝ))) = (7 / 120 : ℝ) * L := by
        rw [hL_eq]; field_simp [ne_of_gt hK_pos, ne_of_gt hk_pos]
      linarith only [h1, h2]
    have h_gn_part : 300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n ≤ (9 / 80 : ℝ) * L := by
      have h_prod_j : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ (9 / 8 : ℝ) * (k_star : ℝ) ^ 2 := by
        have h1 : ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) ≤ (k_star : ℝ) * ((k_star : ℝ) + 1) :=
          mul_le_mul hj1_k hj2_k (by exact_mod_cast Nat.zero_le (j + 2)) (le_of_lt hk_pos)
        have h2 : (k_star : ℝ) * ((k_star : ℝ) + 1) ≤ (9 / 8 : ℝ) * (k_star : ℝ) ^ 2 := by
          nlinarith only [hk8, hk_pos]
        exact le_trans h1 h2
      have h1 : 300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 * gamma_n ≤
          300 * ((9 / 8 : ℝ) * (k_star : ℝ) ^ 2) * L * K ^ 3 * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) := by
        have h_left : 300 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ) * L * K ^ 3 ≤
            300 * ((9 / 8 : ℝ) * (k_star : ℝ) ^ 2) * L * K ^ 3 := by
          have hnn : 0 ≤ L * K ^ 3 := by positivity
          nlinarith only [h_prod_j, hnn]
        exact mul_le_mul h_left hgn_small (le_of_lt hgn_pos) (by positivity)
      have h2 : 300 * ((9 / 8 : ℝ) * (k_star : ℝ) ^ 2) * L * K ^ 3 * (1 / (3000 * K ^ 3 * (k_star : ℝ) ^ 2)) = (9 / 80 : ℝ) * L := by
        field_simp [ne_of_gt hK_pos, ne_of_gt hk_pos]; ring
      linarith only [h1, h2]
    have h41 : (7 / 120 : ℝ) * L + (9 / 80 : ℝ) * L ≤ L / 4 := by linarith only [hL]
    linarith only [hpsi_le, h_eps_part, h_gn_part, h41]
  exact ⟨hpsi_le, hpsi_q⟩

/-- **Inductive step**: `StepInv hSpec tr t` for all `t ≤ j` implies `StepInv hSpec tr (j + 1)`. -/
lemma stepInv_succ {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    {j : ℕ} (hj_lt : j + 1 ≤ k_star)
    (ht_nz : ∀ t ≤ j + 1, tr.r t ≠ 0)
    (hInv_all : ∀ t ≤ j, StepInv hSpec tr t) :
    StepInv hSpec tr (j + 1) := by
  have hInv := hInv_all j (le_refl j)
  have hrj : tr.r j ≠ 0 := ht_nz j (Nat.le_succ j)
  have hrnext : tr.r (j + 1) ≠ 0 := ht_nz (j + 1) (le_refl (j + 1))
  have hB := lemmaB_xi_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hj_lt hrj hrnext hInv
  have hC := lemmaC_psi_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hj_lt ht_nz hInv_all
  have hD := lemmaD_pM_bound hSpec tr hu_pos hu_le k_star hk_ge hgn_small hrj hrnext hC.2 hB.2.2
  have hE := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrj hInv
  have hG := gap_step_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hj_lt hrj hInv
  have hPhi_next : Phi hSpec.2.2.1 (tr.r (j + 1)) ≤ (1 - 1 / (6 * (L / μ))) ^ (j + 1) * Phi hSpec.2.2.1 c := by
    have h1γ_nn : 0 ≤ 1 - 1 / (6 * (L / μ)) := by
      have hK : 1 ≤ L / μ := (one_le_div hSpec.1).mpr hSpec.2.1
      have : 1 / (6 * (L / μ)) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
      linarith only [this]
    calc Phi hSpec.2.2.1 (tr.r (j + 1))
        ≤ (1 - 1 / (6 * (L / μ))) * Phi hSpec.2.2.1 (tr.r j) := hE.1
      _ ≤ (1 - 1 / (6 * (L / μ))) * ((1 - 1 / (6 * (L / μ))) ^ j * Phi hSpec.2.2.1 c) :=
          mul_le_mul_of_nonneg_left hInv.phi_le h1γ_nn
      _ = (1 - 1 / (6 * (L / μ))) ^ (j + 1) * Phi hSpec.2.2.1 c := by rw [pow_succ']; ring
  exact {
    xi_le := hB.1
    xi_eighth := hB.2.1
    psi_le := hC.1
    psi_quarter := hC.2
    pM_le := hD
    phi_le := hPhi_next
    gap_sum_le := hG.1
    gap_half := hG.2
  }

/-- **Full induction**: for every `t ≤ k_star` with `∀ j < t, tr.r j ≠ 0`, `Phi(r_t)` contracts
    and `norm (gap tr t)` satisfies the closed-form stability bound. -/
lemma stepInv_all {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (k_star : ℕ) (hk_ge : 8 * (L / μ) ≤ (k_star : ℝ))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    (t : ℕ) (ht_le : t ≤ k_star) (ht_nonzero : ∀ j < t, tr.r j ≠ 0) :
    Phi hSpec.2.2.1 (tr.r t) ≤ (1 - 1 / (6 * (L / μ))) ^ t * Phi hSpec.2.2.1 c ∧
    norm (gap tr t) ≤
      ((34 * (L / μ) ^ 2 / μ) * eps + (246 * (L / μ) ^ 3 + 9 * (t : ℝ) * (L / μ)) * u) * norm c := by
  have hμ : 0 < μ := hSpec.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  cases t with
  | zero =>
    have h0 := stepInv_zero hSpec tr
    refine ⟨h0.phi_le, ?_⟩
    have hg0 : gap tr 0 = 0 := by
      unfold gap; rw [tr.init_x]; ext i; unfold sub matVec; simp [tr.init_r]
    have hnorm0 : norm (gap tr 0) = 0 := by rw [hg0]; unfold norm normSq; simp
    rw [hnorm0]
    have hcoef_nn : 0 ≤ (34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * ((0 : ℕ) : ℝ) * K) * u := by
      have h1 : 0 ≤ (34 * K ^ 2 / μ) * eps := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (le_of_lt hK_pos) 2)) (le_of_lt hμ)) heps_nn
      have h2 : 0 ≤ (246 * K ^ 3 + 9 * ((0 : ℕ) : ℝ) * K) * u := by positivity
      exact add_nonneg h1 h2
    exact mul_nonneg hcoef_nn (norm_nonneg _)
  | succ m =>
    have hInv_le : ∀ s ≤ m, StepInv hSpec tr s := by
      intro s hs
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        cases s with
        | zero => exact stepInv_zero hSpec tr
        | succ p =>
          apply stepInv_succ hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small (by omega)
          · intro q hq; exact ht_nonzero q (by omega)
          · intro q hq; exact ih q (by omega) (by omega)
    have hInv_m := hInv_le m (le_refl m)
    have hrm : tr.r m ≠ 0 := ht_nonzero m (Nat.lt_succ_self m)
    have hE := lemmaE_contraction hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small hrm hInv_m
    have hG := gap_step_bound hSpec tr heps_nn hu_pos hu_le k_star hk_ge heps_small hgn_small ht_le hrm hInv_m
    have hPhi_next : Phi hSpec.2.2.1 (tr.r (m + 1)) ≤ (1 - 1 / (6 * K)) ^ (m + 1) * Phi hSpec.2.2.1 c := by
      have h1γ_nn : 0 ≤ 1 - 1 / (6 * K) := by
        have : 1 / (6 * K) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
        linarith only [this]
      calc Phi hSpec.2.2.1 (tr.r (m + 1))
          ≤ (1 - 1 / (6 * K)) * Phi hSpec.2.2.1 (tr.r m) := hE.1
        _ ≤ (1 - 1 / (6 * K)) * ((1 - 1 / (6 * K)) ^ m * Phi hSpec.2.2.1 c) :=
            mul_le_mul_of_nonneg_left hInv_m.phi_le h1γ_nn
        _ = (1 - 1 / (6 * K)) ^ (m + 1) * Phi hSpec.2.2.1 c := by rw [pow_succ']; ring
    refine ⟨hPhi_next, ?_⟩
    have hsum_le : ∑ i ∈ Finset.range (m + 1), (Real.sqrt (1 - 1 / (6 * K))) ^ i ≤ 12 * K :=
      geom_half_sum_le K hK (m + 1)
    have hs2_2 : 24 * Real.sqrt 2 ≤ 34 := by
      have hsq : (24 * Real.sqrt 2) ^ 2 ≤ 34 ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have h1 : (2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u) *
          (∑ i ∈ Finset.range (m + 1), (Real.sqrt (1 - 1 / (6 * K))) ^ i) ≤
        (34 * K ^ 2 / μ * eps + 246 * K ^ 3 * u) := by
      have h_mul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u)
      have h2 : (2 * Real.sqrt 2 * K / μ * eps + 19 * K ^ 2 * u) * (12 * K) =
          (24 * Real.sqrt 2) * (K ^ 2 / μ * eps) + 228 * K ^ 3 * u := by ring
      have h_k2_eps : 0 ≤ K ^ 2 / μ * eps := by positivity
      have h_k3_u : 0 ≤ K ^ 3 * u := by positivity
      have h_s2_eps : (24 * Real.sqrt 2) * (K ^ 2 / μ * eps) ≤ 34 * (K ^ 2 / μ * eps) :=
        mul_le_mul_of_nonneg_right hs2_2 h_k2_eps
      have h_eq34 : 34 * (K ^ 2 / μ * eps) = 34 * K ^ 2 / μ * eps := by ring
      nlinarith only [h_mul, h2, h_s2_eps, h_eq34, h_k3_u]
    have hnc : 0 ≤ norm c := norm_nonneg _
    dsimp only [K] at h1
    nlinarith only [hG.1, h1, hnc]

end InductionStructure

end IE43.Proof
