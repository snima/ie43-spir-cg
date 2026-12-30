/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# IE-43 Challenge Statement: Floating-Point CG as the Inner Solver in SPIR

Trusted statement file (Mathlib-only imports).
Formalizes Theorem 1 (Abstract Inexact-Apply CG Stability) and Corollary 1
(IE-43 / SPIR preconditioned normal equations with distortion η ≤ 0.9).
-/

namespace IE43

open scoped BigOperators

section Definitions

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def dot {n : ℕ} (x y : Vec n) : ℝ := ∑ i : Fin n, x i * y i
noncomputable def normSq {n : ℕ} (x : Vec n) : ℝ := ∑ i : Fin n, x i ^ 2
noncomputable def norm {n : ℕ} (x : Vec n) : ℝ := Real.sqrt (normSq x)

def add {n : ℕ} (x y : Vec n) : Vec n := fun i => x i + y i
def sub {n : ℕ} (x y : Vec n) : Vec n := fun i => x i - y i
def smul {n : ℕ} (a : ℝ) (x : Vec n) : Vec n := fun i => a * x i
def matVec {n : ℕ} (M : Mat n) (x : Vec n) : Vec n := fun i => ∑ j : Fin n, M i j * x j

def isSymm {n : ℕ} (M : Mat n) : Prop := ∀ i j : Fin n, M i j = M j i

def hasSpectralBounds {n : ℕ} (M : Mat n) (μ L : ℝ) : Prop :=
  0 < μ ∧ μ ≤ L ∧ isSymm M ∧
  ∀ v : Vec n, μ * normSq v ≤ dot v (matVec M v) ∧ dot v (matVec M v) ≤ L * normSq v

/-- Trace of ordinary floating-point Hestenes–Stiefel CG from `x 0 = 0`, `r 0 = p 0 = c`,
    with inexact operator application `q j = M p j + dq j` (`‖dq j‖ ≤ eps * ‖p j‖`)
    and IEEE-754 rounding parameters `gamma_n` (dot products) and `u` (scalar/vector ops). -/
structure FPCGTrace {n : ℕ} (M : Mat n) (c : Vec n) (eps gamma_n u : ℝ) where
  x : ℕ → Vec n
  r : ℕ → Vec n
  p : ℕ → Vec n
  q : ℕ → Vec n
  dx : ℕ → Vec n
  dr : ℕ → Vec n
  dp : ℕ → Vec n
  dq : ℕ → Vec n
  alpha : ℕ → ℝ
  beta : ℕ → ℝ
  theta_rho : ℕ → ℝ
  theta_alpha : ℕ → ℝ
  theta_beta : ℕ → ℝ
  Delta_sigma : ℕ → ℝ
  init_x : x 0 = 0
  init_r : r 0 = c
  init_p : p 0 = c
  q_def : ∀ j, q j = add (matVec M (p j)) (dq j)
  dq_bound : ∀ j, norm (dq j) ≤ eps * norm (p j)
  theta_rho_bound : ∀ j, |theta_rho j| ≤ gamma_n
  theta_alpha_bound : ∀ j, |theta_alpha j| ≤ u
  theta_beta_bound : ∀ j, |theta_beta j| ≤ u
  Delta_sigma_bound : ∀ j, |Delta_sigma j| ≤ gamma_n * norm (p j) * norm (q j)
  alpha_def : ∀ j, alpha j =
    ((normSq (r j) * (1 + theta_rho j)) / (dot (p j) (q j) + Delta_sigma j)) * (1 + theta_alpha j)
  x_step : ∀ j, x (j + 1) = add (add (x j) (smul (alpha j) (p j))) (dx j)
  dx_bound : ∀ j, norm (dx j) ≤ 3 * u * (norm (x j) + |alpha j| * norm (p j))
  r_step : ∀ j, r (j + 1) = add (sub (r j) (smul (alpha j) (q j))) (dr j)
  dr_bound : ∀ j, norm (dr j) ≤ 3 * u * (norm (r j) + |alpha j| * norm (q j))
  beta_def : ∀ j, r (j + 1) ≠ 0 → beta j =
    ((normSq (r (j + 1)) * (1 + theta_rho (j + 1))) / (normSq (r j) * (1 + theta_rho j))) *
      (1 + theta_beta j)
  p_step : ∀ j, r (j + 1) ≠ 0 → p (j + 1) = add (add (r (j + 1)) (smul (beta j) (p j))) (dp j)
  dp_bound : ∀ j, r (j + 1) ≠ 0 → norm (dp j) ≤ 3 * u * (norm (r (j + 1)) + |beta j| * norm (p j))

end Definitions

section Targets

/-- **Theorem 1 (Abstract Inexact-Apply CG Stability).**
    For any SPD matrix `M` with eigenvalues in `[μ, L]` (`K = L/μ`), approximate apply error `eps`,
    and floating-point parameters `0 ≤ u ≤ gamma_n`, ordinary floating-point CG from `0`
    delivers forward error `≤ ((35 * K^2 / μ^2) * eps + ((247 * K^3 + 9 * k_star * K) / μ) * u) * ‖c‖`
    within `k_star = ⌈12 K ln(2K / max(eps/μ, u))⌉` steps (either at `t = k_star` or at
    an earlier exact-residual termination `r t = 0`). -/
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
          ((247 * (L / μ) ^ 3 + 9 * (k_star : ℝ) * (L / μ)) / μ) * u) * norm c := by
  sorry

/-- **Corollary 1 (IE-43 / SPIR Preconditioned CG with `η ≤ 0.9`).**
    Specializing `μ ≥ 1/4` and `L ≤ 105` (so `K = L/μ ≤ 420`) from `arXiv:2406.03468v3` Lemma 6.3
    for `η ≤ 0.9`, floating-point CG achieves forward error bounded by
    `(200000000 * eps + (80000000000 + 16000 * k_star) * u) * ‖c‖` within `k_star` steps. -/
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
        (200000000 * eps + (80000000000 + 16000 * (k_star : ℝ)) * u) * norm c := by
  sorry

end Targets

end IE43
