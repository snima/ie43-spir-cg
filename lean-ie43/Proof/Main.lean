/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Proof.Induction

/-!
# Main Theorems Assembly for IE-43

Assembles `ie43_abstract_cg_stability_proved` (Theorem 1) and
`ie43_spir_cg_corollary_proved` (Corollary 1) from `stepInv_all`.
-/

namespace IE43.Proof

open IE43

/-- **Theorem 1 (Abstract Inexact-Apply CG Stability)**, proved without `sorry`. -/
theorem ie43_abstract_cg_stability_proved
    {n : ℕ} (_hn : 0 < n) (M : Mat n) (c : Vec n) (μ L eps gamma_n u : ℝ)
    (hSpec : hasSpectralBounds M μ L)
    (hc : c ≠ 0)
    (heps_nn : 0 ≤ eps)
    (hu_pos : 0 < u)
    (hu_le : u ≤ gamma_n)
    (tr : FPCGTrace M c eps gamma_n u)
    (k_star : ℕ)
    (hk_def : k_star = Nat.ceil (12 * (L / μ) * Real.log (2 * (L / μ) / max (eps / μ) u)))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    (t : ℕ) (ht_le : t ≤ k_star)
    (ht_term : t = k_star ∨ tr.r t = 0)
    (ht_nonzero : ∀ j < t, tr.r j ≠ 0) :
    ∀ y_star : Vec n, matVec M y_star = c →
      norm (sub (tr.x t) y_star) ≤
        ((35 * (L / μ) ^ 2 / μ ^ 2) * eps +
          ((247 * (L / μ) ^ 3 + 9 * (k_star : ℝ) * (L / μ)) / μ) * u) * norm c := by
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  set K := L / μ
  have hK : 1 ≤ K := (one_le_div hμ).mpr hSpec.2.1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  -- Bound `tilde_eps := max (eps / μ) u` in `(0, 1]`
  set tilde_eps := max (eps / μ) u
  have hte_pos : 0 < tilde_eps := lt_of_lt_of_le hu_pos (le_max_right _ _)
  have hte_le1 : tilde_eps ≤ 1 := by
    have hk_ge1 : 1 ≤ (k_star : ℝ) := by
      -- Even before using `k_star_lower_bound`, if `k_star = 0` then `heps_small : eps / μ ≤ 1 / 0 = 0` and `hgn_small : gamma_n ≤ 0`, contradicting `0 < u ≤ gamma_n`!
      by_contra hlt
      have hk0 : k_star = 0 := by
        have : (k_star : ℝ) < 1 := by linarith only [hlt]
        exact Nat.lt_one_iff.mp (by exact_mod_cast this)
      rw [hk0] at hgn_small; simp at hgn_small
      linarith only [hu_pos, hu_le, hgn_small]
    have he1 : eps / μ ≤ 1 := by
      have : 1 ≤ 120 * K * (k_star : ℝ) := by nlinarith only [hK, hk_ge1]
      exact le_trans heps_small (div_le_one_of_le₀ (by linarith only [this]) (by positivity))
    have hu1 : u ≤ 1 := by
      have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
      have hk2 : 1 ≤ (k_star : ℝ) ^ 2 := one_le_pow₀ hk_ge1
      have : 1 ≤ 3000 * K ^ 3 * (k_star : ℝ) ^ 2 := by nlinarith only [hK3, hk2]
      exact le_trans hu_le (le_trans hgn_small (div_le_one_of_le₀ (by linarith only [this]) (by positivity)))
    exact max_le he1 hu1
  have hk_lb : 8 * K ≤ (k_star : ℝ) := by
    have hkl := (k_star_lower_bound K tilde_eps hK hte_pos hte_le1).2
    have hceil : 12 * K * Real.log (2 * K / tilde_eps) ≤ (k_star : ℝ) := by
      rw [hk_def]; exact Nat.le_ceil _
    exact le_trans hkl hceil
  have hAll := stepInv_all hSpec tr heps_nn hu_pos hu_le k_star hk_lb heps_small hgn_small t ht_le ht_nonzero
  have hPhi_t := hAll.1
  have hgap_t := hAll.2
  -- Bound `norm (tr.r t)`
  have hr_t_le : norm (tr.r t) ≤ ((1 / 2 : ℝ) * (eps / μ) + (1 / 2 : ℝ) * u) * norm c := by
    rcases ht_term with ht_k | hr0
    · subst t
      have h_norm_sq : norm (tr.r k_star) ^ 2 ≤
          K * (1 - 1 / (6 * K)) ^ k_star * norm c ^ 2 := by
        have h1 : (1 / L) * normSq (tr.r k_star) ≤ Phi hSpec.2.2.1 (tr.r k_star) := (Phi_bounds hSpec _).1
        have h2 : Phi hSpec.2.2.1 c ≤ (1 / μ) * normSq c := (Phi_bounds hSpec c).2
        have h3 : (1 / L) * normSq (tr.r k_star) ≤ (1 - 1 / (6 * K)) ^ k_star * ((1 / μ) * normSq c) := by
          have hpow_nn : 0 ≤ (1 - 1 / (6 * K)) ^ k_star := by
            apply pow_nonneg
            have : 1 / (6 * K) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
            linarith only [this]
          exact le_trans h1 (le_trans hPhi_t (mul_le_mul_of_nonneg_left h2 hpow_nn))
        rw [norm_sq, norm_sq]
        have h4 := mul_le_mul_of_nonneg_left h3 (le_of_lt hL)
        rw [← mul_assoc, mul_one_div_cancel (ne_of_gt hL), one_mul] at h4
        have hL_eq : L * (1 / μ) = K := by dsimp [K]; ring
        calc normSq (tr.r k_star) ≤ L * ((1 - 1 / (6 * K)) ^ k_star * (1 / μ * normSq c)) := h4
          _ = (L * (1 / μ)) * (1 - 1 / (6 * K)) ^ k_star * normSq c := by ring
          _ = K * (1 - 1 / (6 * K)) ^ k_star * normSq c := by rw [hL_eq]
      -- `(1 - 1/(6K))^k_star ≤ exp(-k_star/(6K)) ≤ (tilde_eps / (2*K))^2`
      have h_exp : (1 - 1 / (6 * K)) ^ k_star ≤ (tilde_eps / (2 * K)) ^ 2 := by
        have h1_le_exp : 1 - 1 / (6 * K) ≤ Real.exp (-(1 / (6 * K))) := by
          have := Real.add_one_le_exp (-(1 / (6 * K)))
          linarith only [this]
        have h1_nn : 0 ≤ 1 - 1 / (6 * K) := by
          have : 1 / (6 * K) ≤ 1 / 6 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hK])
          linarith only [this]
        have hpow_exp : (1 - 1 / (6 * K)) ^ k_star ≤ Real.exp (-(k_star : ℝ) / (6 * K)) := by
          calc (1 - 1 / (6 * K)) ^ k_star ≤ (Real.exp (-(1 / (6 * K)))) ^ k_star :=
                pow_le_pow_left₀ h1_nn h1_le_exp k_star
            _ = Real.exp ((k_star : ℝ) * -(1 / (6 * K))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp (-(k_star : ℝ) / (6 * K)) := by ring_nf
        have hk_ceil : 12 * K * Real.log (2 * K / tilde_eps) ≤ (k_star : ℝ) := by
          rw [hk_def]; exact Nat.le_ceil _
        have harg : -(k_star : ℝ) / (6 * K) ≤ -(2 * Real.log (2 * K / tilde_eps)) := by
          have h6K : 0 < 6 * K := by positivity
          rw [neg_div, neg_le_neg_iff, le_div_iff₀ h6K]
          nlinarith only [hk_ceil, hK_pos]
        have hexp_le : Real.exp (-(k_star : ℝ) / (6 * K)) ≤ Real.exp (-(2 * Real.log (2 * K / tilde_eps))) :=
          Real.exp_le_exp.mpr harg
        have hexp_eq : Real.exp (-(2 * Real.log (2 * K / tilde_eps))) = (tilde_eps / (2 * K)) ^ 2 := by
          rw [Real.exp_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul,
              Real.exp_log (by positivity), inv_eq_one_div, div_pow]
          field_simp [ne_of_gt hte_pos, ne_of_gt hK_pos]
        linarith only [hpow_exp, hexp_le, hexp_eq]
      have h_norm_sq2 : norm (tr.r k_star) ^ 2 ≤ ((tilde_eps / (2 * Real.sqrt K)) * norm c) ^ 2 := by
        have hK_sq : K * (tilde_eps / (2 * K)) ^ 2 = (tilde_eps / (2 * Real.sqrt K)) ^ 2 := by
          simp only [div_pow, mul_pow, Real.sq_sqrt (le_of_lt hK_pos)]
          field_simp [ne_of_gt hK_pos]
        calc norm (tr.r k_star) ^ 2 ≤ K * (1 - 1 / (6 * K)) ^ k_star * norm c ^ 2 := h_norm_sq
          _ ≤ K * (tilde_eps / (2 * K)) ^ 2 * norm c ^ 2 := by
              apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left h_exp (le_of_lt hK_pos)
          _ = ((tilde_eps / (2 * Real.sqrt K)) * norm c) ^ 2 := by rw [hK_sq]; ring
      have h_norm_le : norm (tr.r k_star) ≤ (tilde_eps / (2 * Real.sqrt K)) * norm c :=
        le_of_sq_le_sq h_norm_sq2 (mul_nonneg (div_nonneg (le_of_lt hte_pos) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) (norm_nonneg _))
      have hsK1 : 1 ≤ Real.sqrt K := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hK
      have hte_half : tilde_eps / (2 * Real.sqrt K) ≤ tilde_eps / 2 :=
        div_le_div_of_nonneg_left (le_of_lt hte_pos) (by norm_num) (by linarith only [hsK1])
      have hte_sum : tilde_eps ≤ eps / μ + u := by
        dsimp [tilde_eps]
        exact max_le (by linarith only [le_of_lt hu_pos]) (by linarith only [div_nonneg heps_nn (le_of_lt hμ)])
      calc norm (tr.r k_star) ≤ (tilde_eps / (2 * Real.sqrt K)) * norm c := h_norm_le
        _ ≤ (tilde_eps / 2) * norm c := mul_le_mul_of_nonneg_right hte_half (norm_nonneg _)
        _ ≤ ((1 / 2) * (eps / μ) + (1 / 2) * u) * norm c := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
            linarith only [hte_sum]
    · rw [hr0, (norm_eq_zero_iff 0).mpr rfl]
      exact mul_nonneg (by positivity) (norm_nonneg c)
  -- Final forward-error bound: `x_t - y_star = M⁻¹ (g_t - r_t)`
  intro y_star hy_star
  have hdiff : sub (tr.x t) y_star = Minv hSpec.2.2.1 (sub (gap tr t) (tr.r t)) := by
    have hM_diff : matVec M (sub (tr.x t) y_star) = sub (gap tr t) (tr.r t) := by
      unfold gap
      rw [matVec_sub, hy_star]
      ext i; unfold sub; ring
    rw [← hM_diff, Minv_matVec hSpec]
  have h_norm_diff : norm (sub (tr.x t) y_star) ≤ (1 / μ) * (norm (tr.r t) + norm (gap tr t)) := by
    rw [hdiff]
    calc norm (Minv hSpec.2.2.1 (sub (gap tr t) (tr.r t)))
        ≤ (1 / μ) * norm (sub (gap tr t) (tr.r t)) := norm_Minv_le hSpec _
      _ ≤ (1 / μ) * (norm (gap tr t) + norm (tr.r t)) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
      _ = (1 / μ) * (norm (tr.r t) + norm (gap tr t)) := by ring
  have ht_real : (t : ℝ) ≤ (k_star : ℝ) := by exact_mod_cast ht_le
  have hgap_k : norm (gap tr t) ≤ ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) * norm c := by
    have h1 : (t : ℝ) * K * u ≤ (k_star : ℝ) * K * u := by
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hu_pos)
      exact mul_le_mul_of_nonneg_right ht_real (le_of_lt hK_pos)
    calc norm (gap tr t) ≤ ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (t : ℝ) * K) * u) * norm c := hgap_t
      _ ≤ ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) * norm c := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          nlinarith only [h1]
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hK3 : 1 ≤ K ^ 3 := one_le_pow₀ hK
  have hsum_bound : (1 / μ) * (((1 / 2 : ℝ) * (eps / μ) + (1 / 2 : ℝ) * u) * norm c +
      ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) * norm c) ≤
      ((35 * K ^ 2 / μ ^ 2) * eps + ((247 * K ^ 3 + 9 * (k_star : ℝ) * K) / μ) * u) * norm c := by
    have h_eps_term : (1 / μ) * ((1 / 2 : ℝ) * (eps / μ) + (34 * K ^ 2 / μ) * eps) ≤ (35 * K ^ 2 / μ ^ 2) * eps := by
      have h1 : (1 / μ) * ((1 / 2 : ℝ) * (eps / μ) + (34 * K ^ 2 / μ) * eps) =
          ((34 * K ^ 2 + 1 / 2) / μ ^ 2) * eps := by ring
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ heps_nn
      exact div_le_div_of_nonneg_right (by linarith only [hK2]) (sq_nonneg μ)
    have h_u_term : (1 / μ) * ((1 / 2 : ℝ) * u + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) ≤
        ((247 * K ^ 3 + 9 * (k_star : ℝ) * K) / μ) * u := by
      have h1 : (1 / μ) * ((1 / 2 : ℝ) * u + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) =
          ((246 * K ^ 3 + 1 / 2 + 9 * (k_star : ℝ) * K) / μ) * u := by ring
      rw [h1]
      apply mul_le_mul_of_nonneg_right _ (le_of_lt hu_pos)
      exact div_le_div_of_nonneg_right (by linarith only [hK3]) (le_of_lt hμ)
    calc (1 / μ) * (((1 / 2 : ℝ) * (eps / μ) + (1 / 2 : ℝ) * u) * norm c +
          ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) * norm c)
        = ((1 / μ) * ((1 / 2 : ℝ) * (eps / μ) + (34 * K ^ 2 / μ) * eps) +
           (1 / μ) * ((1 / 2 : ℝ) * u + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u)) * norm c := by ring
      _ ≤ ((35 * K ^ 2 / μ ^ 2) * eps + ((247 * K ^ 3 + 9 * (k_star : ℝ) * K) / μ) * u) * norm c :=
          mul_le_mul_of_nonneg_right (add_le_add h_eps_term h_u_term) (norm_nonneg _)
  calc norm (sub (tr.x t) y_star)
      ≤ (1 / μ) * (norm (tr.r t) + norm (gap tr t)) := h_norm_diff
    _ ≤ (1 / μ) * (((1 / 2 : ℝ) * (eps / μ) + (1 / 2 : ℝ) * u) * norm c +
          ((34 * K ^ 2 / μ) * eps + (246 * K ^ 3 + 9 * (k_star : ℝ) * K) * u) * norm c) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hr_t_le hgap_k) (by positivity)
    _ ≤ ((35 * K ^ 2 / μ ^ 2) * eps + ((247 * K ^ 3 + 9 * (k_star : ℝ) * K) / μ) * u) * norm c := hsum_bound

/-- **Corollary 1 (IE-43 / SPIR Preconditioned CG with `η ≤ 0.9`)**, proved without `sorry`. -/
theorem ie43_spir_cg_corollary_proved
    {n : ℕ} (hn : 0 < n) (M : Mat n) (c : Vec n) (μ L eps gamma_n u : ℝ)
    (hSpec : hasSpectralBounds M μ L)
    (hμ_spir : (1 / 4 : ℝ) ≤ μ)
    (hL_spir : L ≤ 105)
    (hc : c ≠ 0)
    (heps_nn : 0 ≤ eps)
    (hu_pos : 0 < u)
    (hu_le : u ≤ gamma_n)
    (tr : FPCGTrace M c eps gamma_n u)
    (k_star : ℕ)
    (hk_def : k_star = Nat.ceil (12 * (L / μ) * Real.log (2 * (L / μ) / max (eps / μ) u)))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    (t : ℕ) (ht_le : t ≤ k_star)
    (ht_term : t = k_star ∨ tr.r t = 0)
    (ht_nonzero : ∀ j < t, tr.r j ≠ 0) :
    ∀ y_star : Vec n, matVec M y_star = c →
      norm (sub (tr.x t) y_star) ≤
        (200000000 * eps + (80000000000 + 16000 * (k_star : ℝ)) * u) * norm c := by
  intro y_star hy_star
  have h1 := ie43_abstract_cg_stability_proved hn M c μ L eps gamma_n u hSpec hc heps_nn hu_pos hu_le
    tr k_star hk_def heps_small hgn_small t ht_le ht_term ht_nonzero y_star hy_star
  have hμ : 0 < μ := hSpec.1
  have hK_le : L / μ ≤ 420 := by
    rw [div_le_iff₀ hμ]; linarith only [hμ_spir, hL_spir]
  have hK_nn : 0 ≤ L / μ := div_nonneg (le_trans (le_of_lt hμ) hSpec.2.1) (le_of_lt hμ)
  have hμ_sq : (1 / 16 : ℝ) ≤ μ ^ 2 := by nlinarith only [hμ_spir]
  have h_eps_c : 35 * (L / μ) ^ 2 / μ ^ 2 ≤ 200000000 := by
    have hK2 : (L / μ) ^ 2 ≤ 420 ^ 2 := pow_le_pow_left₀ hK_nn hK_le 2
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hK2, hμ_sq]
  have h_u_c : (247 * (L / μ) ^ 3 + 9 * (k_star : ℝ) * (L / μ)) / μ ≤
      80000000000 + 16000 * (k_star : ℝ) := by
    have hK3 : (L / μ) ^ 3 ≤ 420 ^ 3 := pow_le_pow_left₀ hK_nn hK_le 3
    have hk_nn : 0 ≤ (k_star : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ hμ]
    nlinarith only [hK3, hK_le, hμ_spir, hk_nn]
  calc norm (sub (tr.x t) y_star)
      ≤ ((35 * (L / μ) ^ 2 / μ ^ 2) * eps +
          ((247 * (L / μ) ^ 3 + 9 * (k_star : ℝ) * (L / μ)) / μ) * u) * norm c := h1
    _ ≤ (200000000 * eps + (80000000000 + 16000 * (k_star : ℝ)) * u) * norm c := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact add_le_add (mul_le_mul_of_nonneg_right h_eps_c heps_nn)
          (mul_le_mul_of_nonneg_right h_u_c (le_of_lt hu_pos))

end IE43.Proof
