/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Challenge
import Proof.Main

/-!
# IE-43 Verified Solution

Proves the exact targets `IE43.ie43_abstract_cg_stability` and `IE43.ie43_spir_cg_corollary`
from `Challenge.lean` with zero `sorry` and standard Lean axioms only.
-/

namespace IE43.Solution

open IE43

/-- **Theorem 1 (Abstract Inexact-Apply CG Stability)** — exact type match to `IE43.ie43_abstract_cg_stability`. -/
theorem ie43_abstract_cg_stability
    {n : ℕ} (hn : 0 < n) (M : Mat n) (c : Vec n) (μ L eps gamma_n u : ℝ)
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
          ((247 * (L / μ) ^ 3 + 9 * (k_star : ℝ) * (L / μ)) / μ) * u) * norm c :=
  IE43.Proof.ie43_abstract_cg_stability_proved hn M c μ L eps gamma_n u hSpec hc heps_nn hu_pos hu_le
    tr k_star hk_def heps_small hgn_small t ht_le ht_term ht_nonzero

/-- **Corollary 1 (IE-43 / SPIR Preconditioned CG with `η ≤ 0.9`)** — exact type match to `IE43.ie43_spir_cg_corollary`. -/
theorem ie43_spir_cg_corollary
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
        (200000000 * eps + (80000000000 + 16000 * (k_star : ℝ)) * u) * norm c :=
  IE43.Proof.ie43_spir_cg_corollary_proved hn M c μ L eps gamma_n u hSpec hμ_spir hL_spir hc
    heps_nn hu_pos hu_le tr k_star hk_def heps_small hgn_small t ht_le ht_term ht_nonzero

end IE43.Solution
