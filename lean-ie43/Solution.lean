/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Challenge
import Proof.Main
import Proof.Bridge
import Proof.Stable

/-!
# IE-43 Verified Solution

Proves the exact targets `IE43.ie43_abstract_cg_stability`, `IE43.ie43_spir_cg_corollary`,
`IE43.Spir.cg_inner_solver`, `IE43.Spir.cg_inner_solver_stable` and `IE43.Spir.diagonal_example` from `Challenge.lean` with zero `sorry` and standard Lean axioms only.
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

namespace Spir
open Matrix IE43.Spir

/-- **CG as the inner solver in SPIR** — exact type match to `IE43.Spir.cg_inner_solver`. -/
theorem cg_inner_solver {m n d : ℕ} (hn : 0 < n) (hm : n ≤ m) (hd : n ≤ d) (height : d ≤ n ^ 3)
    {u s κ b : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ) (hb : 0 ≤ b)
    (A : Rect m n) (S : Rect d m) (B : Rect d n) (R : Mat n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (qr : HouseholderQR hd u B R)
    (small : dimSmall m n b * (κ * u) ≤ 1)
    (op : ℕ → Vec n → Vec n) (apply : FourFactorApply A R u op) (L : CGNoise n u)
    (c c' : Vec n) (input : ∀ i, |c' i - c i| ≤ u * |c i|) :
    let M := (R⁻¹)ᵀ * Aᵀ * A * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ stepLimit m n κ u ∧
      (k = stepLimit m n κ u ∨ (cg L op c' k).r = 0) ∧
      (∀ i < k, (cg L op c' i).r ≠ 0) ∧
      stepLimit m n κ u ≤ Nat.ceil (5040 * Real.log (21 / u)) ∧
      (∀ i < k, pq L op i (cg L op c' i).p ≠ 0 ∧ rr L i (cg L op c' i).r ≠ 0) ∧
      norm (sub (cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ dimError m n * (κ * u) * norm c := by
  exact IE43.Bridge.cg_inner_solver hn hm hd height hu hs hκ hb A S B R upper lower distortion
    sketch qr small op apply L c c' input

/-- **The binary64 example with `κ₂(M) = 225`** — exact type match to `IE43.Spir.diagonal_example`. -/
theorem diagonal_example {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 10 ^ 6) (B R : Mat 64)
    (sketch : ∀ x, norm (sub (B *ᵥ x) (exampleSketch *ᵥ x)) ≤ b * (1 / 2 ^ 53) * norm x)
    (qr : HouseholderQR le_rfl (1 / 2 ^ 53) B R)
    (op : ℕ → Vec 64 → Vec 64) (apply : FourFactorApply (1 : Rect 64 64) R (1 / 2 ^ 53) op)
    (L : CGNoise 64 (1 / 2 ^ 53))
    (c c' : Vec 64) (input : ∀ i, |c' i - c i| ≤ 1 / 2 ^ 53 * |c i|) :
    let M := (R⁻¹)ᵀ * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ 44000 ∧
      (k = stepLimit 64 64 1 (1 / 2 ^ 53) ∨ (cg L op c' k).r = 0) ∧
      (∀ i < k, (cg L op c' i).r ≠ 0) ∧
      (∀ i < k, pq L op i (cg L op c' i).p ≠ 0 ∧ rr L i (cg L op c' i).r ≠ 0) ∧
      norm (sub (cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ 1 / 30000 * norm c := by
  exact IE43.Bridge.diagonal_example hb hb' B R sketch qr op apply L c c' input

/-- **CG as the inner solver in SPIR, from standard error bounds** — exact type match to
`IE43.Spir.cg_inner_solver_stable`. -/
theorem cg_inner_solver_stable {m n d : ℕ} (hn : 0 < n)
    {u s κ a b g q : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hg : 1 ≤ g) (hq : 0 ≤ q)
    (A : Rect m n) (S : Rect d m) (B : Rect d n) (R : Mat n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (qr : StableQR B R q u s)
    (small : stableSmall a b g q * (κ * u) ≤ 1)
    (op : ℕ → Vec n → Vec n) (apply : StableApply A R a u s op) (F : StableCG n g u)
    (c c' : Vec n) (input : norm (sub c' c) ≤ u * norm c) :
    let M := (R⁻¹)ᵀ * Aᵀ * A * R⁻¹
    IsUnit R.det ∧ IsUnit M.det ∧ ∃ k,
      k ≤ stableLimit n a g κ u ∧
      (k = stableLimit n a g κ u ∨ (stableCG F op c' k).r = 0) ∧
      (∀ i < k, (stableCG F op c' i).r ≠ 0) ∧
      stableLimit n a g κ u ≤ Nat.ceil (5040 * Real.log (21 / u)) ∧
      (∀ i < k, F.dot 1 i (stableCG F op c' i).p (op i (stableCG F op c' i).p) ≠ 0 ∧
        F.dot 0 i (stableCG F op c' i).r (stableCG F op c' i).r ≠ 0) ∧
      norm (sub (stableCG F op c' k).x (M⁻¹ *ᵥ c)) ≤ stableError n a g * (κ * u) * norm c := by
  exact IE43.Stable.cg_inner_solver_stable hn hu hs hκ ha hb hg hq A S B R upper lower distortion
    sketch qr small op apply F c c' input

end Spir

end IE43.Solution
