/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# IE-43 Challenge Statement: Floating-Point CG as the Inner Solver in SPIR

Trusted statement file (Mathlib-only imports).
Formalizes Theorem 1 (Abstract Inexact-Apply CG Stability) and Corollary 1
(IE-43 / SPIR preconditioned normal equations with distortion η ≤ 0.9).
The last section states the operation-level target `Spir.cg_inner_solver`. There the QR loop,
both triangular solves, all products and the CG recurrence are written out with one relative
error per operation, and no accuracy of the QR factor or of a solve is assumed.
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

/-! ## Operation-level statement

Every rounded operation returns the exact result times `1 + δ` with `|δ| ≤ u`. The errors are
arbitrary and may differ between operations. Overflow and underflow are outside the model. -/
namespace Spir
open Matrix

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

/-- Errors in a left-to-right dot product: `e` for products, `f` for sums. The first sum is exact. -/
structure DotNoise (u : ℝ) where
  e : ℕ → ℝ
  f : ℕ → ℝ
  first : f 0 = 0
  prod : ∀ j, |e j| ≤ u
  sum : ∀ j, |f j| ≤ u

def accumulate (a e f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (accumulate a e f k + a k * (1 + e k)) * (1 + f k)

noncomputable def roundedDot {n : ℕ} {u : ℝ} (D : DotNoise u) (x y : Vec n) : ℝ :=
  accumulate (fun i => if h : i < n then x ⟨i, h⟩ * y ⟨i, h⟩ else 0) D.e D.f n

noncomputable def roundedMatVec {m n : ℕ} {u : ℝ} (A : Rect m n) (x : Vec n)
    (D : Fin m → DotNoise u) : Vec m := fun i => roundedDot (D i) (A i) x

/-- Errors in a componentwise multiply-add. -/
structure PairNoise (n : ℕ) (u : ℝ) where
  e : Vec n
  f : Vec n
  prod : ∀ i, |e i| ≤ u
  sum : ∀ i, |f i| ≤ u

/-- Rounded `x + a p`, with separate product and sum. -/
def roundedAxpy {n : ℕ} {u : ℝ} (N : PairNoise n u) (x : Vec n) (a : ℝ) (p : Vec n) : Vec n :=
  fun i => (x i + a * p i * (1 + N.e i)) * (1 + N.f i)

/-- Substitution for one unknown `x i`: from the running value `t`, subtract the products
`a j * x j` one at a time, then divide by the pivot. Any visit order is allowed. -/
inductive SolveRow {n : ℕ} (a x : Vec n) (i : Fin n) (u : ℝ) : Finset (Fin n) → ℝ → Prop
  | divide (t δ : ℝ) (hd : |δ| ≤ u) (hx : x i = t / a i * (1 + δ)) : SolveRow a x i u {i} t
  | subtract {s : Finset (Fin n)} (j : Fin n) (hj : j ∉ s) (t δ η : ℝ)
      (hd : |δ| ≤ u) (he : |η| ≤ u)
      (rest : SolveRow a x i u s ((t - a j * x j * (1 + δ)) * (1 + η))) :
      SolveRow a x i u (insert j s) t

/-- `x` is a computed solution of `T x = p` by substitution. -/
def RoundedSolve {n : ℕ} (T : Mat n) (p x : Vec n) (u : ℝ) : Prop :=
  ∀ i, SolveRow (T i) x i u Finset.univ (p i)

/-- Step `j` of unblocked Householder QR, `C` to `C'`. The active part `x` of column `j` is
its part from row `j` down. It is replaced by `ρ e_j`, where `ρ` is the rounded norm of `x` with
the sign opposite to `x_j`. The vector `v` is the rounded `x - ρ e_j`. Each later column `X`
becomes the rounded `X - a v` with `a = 2 (vᵀX) / (vᵀv)`. Earlier columns are kept.
A column with zero active part is skipped. -/
def HouseholderStep {d n : ℕ} (hd : n ≤ d) (u : ℝ) (j : Fin n) (C C' : Rect d n) : Prop :=
  let piv : Fin d := Fin.castLE hd j
  let x : Vec d := fun i => if i < piv then 0 else C i j
  (x = 0 ∧ C' = C) ∨
  (x ≠ 0 ∧ ∃ (D : DotNoise u) (δ : ℝ) (v : Vec d), |δ| ≤ u ∧
    let ρ := (if 0 ≤ x piv then -1 else 1) * (Real.sqrt (roundedDot D x x) * (1 + δ))
    (∀ i, |v i - (x i - if i = piv then ρ else 0)| ≤ u * |x i - if i = piv then ρ else 0|) ∧
    (∀ i, C' i j = if i < piv then C i j else if i = piv then ρ else 0) ∧
    (∀ k < j, ∀ i, C' i k = C i k) ∧
    ∀ k, j < k → ∃ (E F : DotNoise u) (η : ℝ) (N : PairNoise d u), |η| ≤ u ∧
      (fun i => C' i k) = roundedAxpy N (fun i => C i k)
        (-(2 * roundedDot E v (fun i => C i k) / roundedDot F v v * (1 + η))) v)

/-- `R` is the leading `n × n` block after the `n` Householder steps applied to `B`. -/
def HouseholderQR {d n : ℕ} (hd : n ≤ d) (u : ℝ) (B : Rect d n) (R : Mat n) : Prop :=
  ∃ C : ℕ → Rect d n, C 0 = B ∧
    (∀ j : Fin n, HouseholderStep hd u j (C j) (C (j + 1))) ∧
    ∀ i k, R i k = C n (Fin.castLE hd i) k

/-- The four factors applied in order: solve with `R`, multiply by `A`, multiply by `Aᵀ`,
solve with `Rᵀ`. The errors may depend on the step and on the vector. -/
def FourFactorApply {m n : ℕ} (A : Rect m n) (R : Mat n) (u : ℝ) (op : ℕ → Vec n → Vec n) :
    Prop :=
  ∀ i p, ∃ (x : Vec n) (D : Fin m → DotNoise u) (E : Fin n → DotNoise u),
    RoundedSolve R p x u ∧
    RoundedSolve Rᵀ (roundedMatVec Aᵀ (roundedMatVec A x D) E) (op i p) u

/-- Errors in the dots, divisions and vector updates of CG. -/
structure CGNoise (n : ℕ) (u : ℝ) where
  rho : ℕ → Vec n → DotNoise u
  sigma : ℕ → Vec n → Vec n → DotNoise u
  divA : ℕ → ℝ → ℝ → ℝ
  divB : ℕ → ℝ → ℝ → ℝ
  axpy : Fin 3 → ℕ → Vec n → ℝ → Vec n → PairNoise n u
  boundA : ∀ i x y, |divA i x y| ≤ u
  boundB : ∀ i x y, |divB i x y| ≤ u

structure CGState (n : ℕ) where
  x : Vec n
  r : Vec n
  p : Vec n

section CG
variable {n : ℕ} {u : ℝ} (L : CGNoise n u) (op : ℕ → Vec n → Vec n)

noncomputable def rr (i : ℕ) (r : Vec n) : ℝ := roundedDot (L.rho i r) r r
noncomputable def pq (i : ℕ) (p : Vec n) : ℝ := roundedDot (L.sigma i p (op i p)) p (op i p)

/-- One step of ordinary Hestenes–Stiefel CG. -/
noncomputable def cgStep (i : ℕ) (s : CGState n) : CGState n :=
  let a := rr L i s.r / pq L op i s.p * (1 + L.divA i (rr L i s.r) (pq L op i s.p))
  let x := roundedAxpy (L.axpy 0 i s.x a s.p) s.x a s.p
  let r := roundedAxpy (L.axpy 1 i s.r (-a) (op i s.p)) s.r (-a) (op i s.p)
  let b := rr L (i + 1) r / rr L i s.r * (1 + L.divB i (rr L (i + 1) r) (rr L i s.r))
  ⟨x, r, roundedAxpy (L.axpy 2 i r b s.p) r b s.p⟩

/-- CG from zero. -/
noncomputable def cg (c : Vec n) : ℕ → CGState n
  | 0 => ⟨0, c, c⟩
  | i + 1 => cgStep L op i (cg c i)
end CG

/-- Polynomial factors in the dimensions. -/
def dimApply (m n : ℕ) : ℝ := 31284 * (n : ℝ) ^ 2 + 264 * m * n
def dimNoise (m n : ℕ) : ℝ := dimApply m n + 60000 * (n : ℝ)
def dimSmall (m n : ℕ) (b : ℝ) : ℝ := 50000000 * dimNoise m n + 2 * m + 500 * (b + 600 * (n : ℝ) ^ 5)
def dimError (m n : ℕ) : ℝ :=
  8 * (251 * dimNoise m n + 65000 * 200000 * (n : ℝ)) +
    2 * 10 ^ 23 * ((30 * n + 1 : ℕ) : ℝ) ^ 5 * dimNoise m n + 4

/-- The step limit. It depends only on the dimensions, `κ` and `u`. -/
noncomputable def stepLimit (m n : ℕ) (κ u : ℝ) : ℕ :=
  let N := Nat.ceil (1400 * Real.log (21 / (dimApply m n * (κ * u) + 30000 * (2 * (n : ℝ) * u))))
  if N ≤ 200000 * n then N else min (30 * n) (Nat.ceil (5040 * Real.log (21 / u)))

/-- **CG as the inner solver in SPIR (IE-43).** Let `s` and `s / κ` bound the singular values of
`A` from above and below, let the sketch `S` have distortion at most `0.9` on the range of `A` and
at most `n ^ 3` rows, and let the stored sketch `B` satisfy `‖B x - S A x‖ ≤ b u s ‖x‖`. Compute
`R` from `B` by Householder QR. If `κ u` is at most the inverse of a polynomial in the
dimensions, then CG from zero with the four factors applied separately, stopped at the first zero
residual or at `stepLimit`, has nonzero denominators, takes at most `⌈5040 log (21 / u)⌉` steps
and has forward error at most a polynomial in the dimensions times `κ u ‖c‖`. -/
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
  sorry

/-- The sketch `diag(1/8, 15/8, 1, …, 1)`. With `A = I` it has distortion `7/8`, and without
rounding the preconditioned matrix has condition number `225`. -/
noncomputable def exampleSketch : Mat 64 :=
  diagonal fun i => if i.val = 0 then 1 / 8 else if i.val = 1 then 15 / 8 else 1

/-- **The case `A = I₆₄`, `S = diag(1/8, 15/8, 1, …, 1)` in binary64 (`u = 2⁻⁵³`).**
There is no smallness condition left. `B` is any stored sketch within `10⁶ u` of `S`, and `R` is
any factor computed from it by Householder QR. -/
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
  sorry

/-! ## Statement from standard error bounds

This form does not fix an implementation. It uses only the kind of bounds that hold for
backward stable QR, backward stable triangular solves and stable products. Blocked algorithms,
fused multiply-add and other summation orders are allowed when they satisfy these bounds.
The numbers `a`, `b`, `g`, `q` stand for the dimension factors of the kernels. -/

/-- `R` is a backward stable QR factor of `B`: some `Q` with orthonormal columns has
`‖Q R x - B x‖ ≤ q u s ‖x‖`. -/
def StableQR {d n : ℕ} (B : Rect d n) (R : Mat n) (q u s : ℝ) : Prop :=
  ∃ Q : Rect d n, Qᵀ * Q = 1 ∧ ∀ x, norm (sub (Q *ᵥ R *ᵥ x) (B *ᵥ x)) ≤ q * u * s * norm x

/-- `x` solves a system whose matrix differs from `T` by at most `a u s` in norm. -/
def StableSolve {n : ℕ} (T : Mat n) (p x : Vec n) (a u s : ℝ) : Prop :=
  ∃ E : Mat n, (T + E) *ᵥ x = p ∧ ∀ z, norm (E *ᵥ z) ≤ a * u * s * norm z

/-- The four factors applied in order, each with its standard error bound. -/
def StableApply {m n : ℕ} (A : Rect m n) (R : Mat n) (a u s : ℝ)
    (op : ℕ → Vec n → Vec n) : Prop :=
  ∀ i p, ∃ (x : Vec n) (y : Vec m) (z : Vec n),
    StableSolve R p x a u s ∧
    norm (sub y (A *ᵥ x)) ≤ a * u * s * norm x ∧
    norm (sub z (Aᵀ *ᵥ y)) ≤ a * u * s * norm y ∧
    StableSolve Rᵀ z (op i p) a u s

/-- Computed dots, quotients and updates `x + α p` in CG, with their standard error bounds. -/
structure StableCG (n : ℕ) (g u : ℝ) where
  dot : Fin 2 → ℕ → Vec n → Vec n → ℝ
  quot : Fin 2 → ℕ → ℝ → ℝ → ℝ
  update : Fin 3 → ℕ → Vec n → ℝ → Vec n → Vec n
  dot_bound : ∀ k i x y, |dot k i x y - IE43.dot x y| ≤ g * u * norm x * norm y
  quot_bound : ∀ k i x y, |quot k i x y - x / y| ≤ u * |x / y|
  update_bound : ∀ k i x α p,
    norm (sub (update k i x α p) (add x (smul α p))) ≤ 3 * u * (norm x + |α| * norm p)

/-- One step of ordinary CG with the computed kernels. -/
def stableStep {n : ℕ} {g u : ℝ} (F : StableCG n g u) (op : ℕ → Vec n → Vec n) (i : ℕ)
    (s : CGState n) : CGState n :=
  let w := op i s.p
  let α := F.quot 0 i (F.dot 0 i s.r s.r) (F.dot 1 i s.p w)
  let r := F.update 1 i s.r (-α) w
  let β := F.quot 1 i (F.dot 0 (i + 1) r r) (F.dot 0 i s.r s.r)
  ⟨F.update 0 i s.x α s.p, r, F.update 2 i r β s.p⟩

/-- CG from zero with the computed kernels. -/
def stableCG {n : ℕ} {g u : ℝ} (F : StableCG n g u) (op : ℕ → Vec n → Vec n) (c : Vec n) :
    ℕ → CGState n
  | 0 => ⟨0, c, c⟩
  | i + 1 => stableStep F op i (stableCG F op c i)

/-- Error factor of the solves, products and dots. -/
def kernelFactor (a g : ℝ) : ℝ := 15774 * a + 30000 * g
def stableSmall (a b g q : ℝ) : ℝ := 50000000 * kernelFactor a g + 500 * (b + q)
def stableError (n : ℕ) (a g : ℝ) : ℝ :=
  8 * (251 * kernelFactor a g + 65000 * 200000 * (n : ℝ)) +
    2 * 10 ^ 23 * ((30 * n + 1 : ℕ) : ℝ) ^ 5 * kernelFactor a g + 4

noncomputable def stableLimit (n : ℕ) (a g κ u : ℝ) : ℕ :=
  let N := Nat.ceil (1400 * Real.log (21 / (15774 * a * (κ * u) + 30000 * (g * u))))
  if N ≤ 200000 * n then N else min (30 * n) (Nat.ceil (5040 * Real.log (21 / u)))

/-- **CG as the inner solver in SPIR, from standard error bounds (IE-43).** If `a`, `b`, `g`, `q`
are polynomials in the dimensions, the precision condition and the error bound have the form
`κ u ≤ 1 / poly` and `poly κ u ‖c‖`. -/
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
  sorry

end Spir

end IE43
