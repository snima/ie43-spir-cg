/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Challenge
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Spectral Bridge and Euclidean Norm Helpers for IE-43

Adapts the `IE-20` `SpectralBridge.lean` / `CGShadowing.lean` pattern to `IE43.Challenge`.
-/

namespace IE43.Proof

open IE43
open scoped BigOperators

section VecLemmas

lemma normSq_nonneg {n : ℕ} (x : Vec n) : 0 ≤ normSq x :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

lemma norm_nonneg {n : ℕ} (x : Vec n) : 0 ≤ norm x :=
  Real.sqrt_nonneg _

lemma norm_sq {n : ℕ} (x : Vec n) : norm x ^ 2 = normSq x := by
  unfold norm
  exact Real.sq_sqrt (normSq_nonneg x)

lemma dot_self {n : ℕ} (x : Vec n) : dot x x = normSq x := by
  unfold dot normSq
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_comm {n : ℕ} (x y : Vec n) : dot x y = dot y x := by
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_add_left {n : ℕ} (x y z : Vec n) : dot (add x y) z = dot x z + dot y z := by
  unfold dot add
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_add_right {n : ℕ} (x y z : Vec n) : dot x (add y z) = dot x y + dot x z := by
  rw [dot_comm, dot_add_left, dot_comm x y, dot_comm x z]

lemma dot_sub_left {n : ℕ} (x y z : Vec n) : dot (sub x y) z = dot x z - dot y z := by
  unfold dot sub
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_sub_right {n : ℕ} (x y z : Vec n) : dot x (sub y z) = dot x y - dot x z := by
  rw [dot_comm, dot_sub_left, dot_comm x y, dot_comm x z]

lemma dot_smul_left {n : ℕ} (a : ℝ) (x y : Vec n) : dot (smul a x) y = a * dot x y := by
  unfold dot smul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma dot_smul_right {n : ℕ} (a : ℝ) (x y : Vec n) : dot x (smul a y) = a * dot x y := by
  rw [dot_comm, dot_smul_left, dot_comm]

lemma normSq_eq_zero_iff {n : ℕ} (x : Vec n) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hi : x i ^ 2 = 0 := by
      have hle : x i ^ 2 ≤ normSq x :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      linarith [sq_nonneg (x i)]
    exact sq_eq_zero_iff.mp hi
  · intro h
    subst h
    unfold normSq
    simp

lemma norm_eq_zero_iff {n : ℕ} (x : Vec n) : norm x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hsq : normSq x = 0 := by
      rw [← norm_sq x, h]
      norm_num
    exact (normSq_eq_zero_iff x).mp hsq
  · intro h
    unfold norm
    rw [(normSq_eq_zero_iff x).mpr h]
    simp

lemma norm_pos_of_ne_zero {n : ℕ} {x : Vec n} (hx : x ≠ 0) : 0 < norm x :=
  lt_of_le_of_ne (norm_nonneg x) (Ne.symm (mt (norm_eq_zero_iff x).mp hx))

lemma normSq_pos_of_ne_zero {n : ℕ} {x : Vec n} (hx : x ≠ 0) : 0 < normSq x := by
  rw [← norm_sq x]
  exact sq_pos_of_pos (norm_pos_of_ne_zero hx)

lemma abs_dot_le {n : ℕ} (x y : Vec n) : |dot x y| ≤ norm x * norm y := by
  have hcs : (dot x y) ^ 2 ≤ normSq x * normSq y := by
    unfold dot normSq
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  rw [← norm_sq x, ← norm_sq y, ← mul_pow] at hcs
  have hmul : 0 ≤ norm x * norm y := mul_nonneg (norm_nonneg x) (norm_nonneg y)
  exact abs_le.mpr (abs_le_of_sq_le_sq' hcs hmul)

lemma norm_add_le {n : ℕ} (x y : Vec n) : norm (add x y) ≤ norm x + norm y := by
  have hsq : normSq (add x y) ≤ (norm x + norm y) ^ 2 := by
    have hsum : normSq (add x y) = normSq x + 2 * dot x y + normSq y := by
      unfold normSq add dot
      simp only [add_sq]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; congr 1
      apply Finset.sum_congr rfl; intro i _; ring
    have hcs := le_trans (le_abs_self (dot x y)) (abs_dot_le x y)
    rw [hsum, ← norm_sq x, ← norm_sq y]
    nlinarith only [hcs]
  calc norm (add x y)
      = Real.sqrt (normSq (add x y)) := rfl
    _ ≤ Real.sqrt ((norm x + norm y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = norm x + norm y := Real.sqrt_sq (add_nonneg (norm_nonneg x) (norm_nonneg y))

lemma norm_sub_le {n : ℕ} (x y : Vec n) : norm (sub x y) ≤ norm x + norm y := by
  have heq : sub x y = add x (smul (-1) y) := by
    ext i; unfold sub add smul; ring
  have hneg : norm (smul (-1) y) = norm y := by
    unfold norm normSq smul
    congr 1; apply Finset.sum_congr rfl; intro i _; ring
  rw [heq, ← hneg]
  exact norm_add_le x (smul (-1) y)

lemma norm_smul {n : ℕ} (a : ℝ) (x : Vec n) : norm (smul a x) = |a| * norm x := by
  unfold norm normSq smul
  have hsum : ∑ i : Fin n, (a * x i) ^ 2 = a ^ 2 * ∑ i : Fin n, x i ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

lemma matVec_add {n : ℕ} (M : Mat n) (x y : Vec n) :
    matVec M (add x y) = add (matVec M x) (matVec M y) := by
  ext i
  unfold matVec add
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

lemma matVec_sub {n : ℕ} (M : Mat n) (x y : Vec n) :
    matVec M (sub x y) = sub (matVec M x) (matVec M y) := by
  ext i
  unfold matVec sub
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

lemma matVec_smul {n : ℕ} (M : Mat n) (a : ℝ) (x : Vec n) :
    matVec M (smul a x) = smul a (matVec M x) := by
  ext i
  unfold matVec smul
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

lemma dot_matVec_symm {n : ℕ} {M : Mat n} (hSym : isSymm M) (x y : Vec n) :
    dot x (matVec M y) = dot (matVec M x) y := by
  unfold dot matVec
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hSym j i]
  ring

end VecLemmas

section Spectral

noncomputable def toEucl {n : ℕ} (x : Vec n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x

lemma eucl_norm_sq {n : ℕ} (x : Vec n) : ‖toEucl x‖ ^ 2 = normSq x := by
  rw [EuclideanSpace.norm_sq_eq]
  unfold normSq
  apply Finset.sum_congr rfl
  intro i _
  simp [toEucl, Real.norm_eq_abs, sq_abs]

lemma toEucl_inner {n : ℕ} (x y : Vec n) : inner ℝ (toEucl x) (toEucl y) = dot x y := by
  rw [PiLp.inner_apply]
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp [toEucl, RCLike.inner_apply, mul_comm]

lemma isSymm_isHermitian {n : ℕ} {M : Mat n} (hSym : isSymm M) :
    Matrix.IsHermitian M := by
  ext i j
  change M j i = M i j
  exact hSym j i

lemma spectral_coords {n : ℕ} {M : Mat n} (hSym : isSymm M) (x : Vec n) :
    let hM := isSymm_isHermitian hSym
    let b := hM.eigenvectorBasis
    let c : Fin n → ℝ := fun i => inner ℝ (b i) (toEucl x)
    normSq x = ∑ i : Fin n, c i ^ 2 ∧
    dot x (matVec M x) = ∑ i : Fin n, hM.eigenvalues i * c i ^ 2 ∧
    normSq (matVec M x) = ∑ i : Fin n, (hM.eigenvalues i * c i) ^ 2 := by
  intro hM b c
  have hinner_Mx : ∀ i : Fin n, inner ℝ (b i) (toEucl (matVec M x)) = hM.eigenvalues i * c i := by
    intro i
    change inner ℝ (toEucl (b i).ofLp) (toEucl (matVec M x)) = hM.eigenvalues i * c i
    rw [toEucl_inner, dot_matVec_symm hSym]
    change dot (Matrix.mulVec M (b i).ofLp) x = hM.eigenvalues i * c i
    rw [hM.mulVec_eigenvectorBasis i, ← toEucl_inner]
    have hsmul : toEucl (hM.eigenvalues i • (b i).ofLp) = hM.eigenvalues i • b i := rfl
    rw [hsmul, inner_smul_left, conj_trivial]
  have hsq : normSq x = ∑ i : Fin n, c i ^ 2 := by
    rw [← eucl_norm_sq, ← b.sum_sq_norm_inner_right (toEucl x)]
    apply Finset.sum_congr rfl; intro i _; rw [Real.norm_eq_abs, sq_abs]
  have hMx_sq : normSq (matVec M x) = ∑ i : Fin n, (hM.eigenvalues i * c i) ^ 2 := by
    rw [← eucl_norm_sq, ← b.sum_sq_norm_inner_right (toEucl (matVec M x))]
    apply Finset.sum_congr rfl; intro i _; rw [hinner_Mx i, Real.norm_eq_abs, sq_abs]
  have hdot : dot x (matVec M x) = ∑ i : Fin n, hM.eigenvalues i * c i ^ 2 := by
    have hrep : toEucl x = ∑ i : Fin n, c i • b i := (b.sum_repr' (toEucl x)).symm
    rw [← toEucl_inner, hrep, sum_inner]
    apply Finset.sum_congr rfl; intro i _
    rw [inner_smul_left, conj_trivial, hinner_Mx i]; ring
  exact ⟨hsq, hdot, hMx_sq⟩

lemma eigenvalue_bounds {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (i : Fin n) :
    μ ≤ (isSymm_isHermitian hSpec.2.2.1).eigenvalues i ∧
    (isSymm_isHermitian hSpec.2.2.1).eigenvalues i ≤ L := by
  let hM := isSymm_isHermitian hSpec.2.2.1
  let v : Vec n := (hM.eigenvectorBasis i).ofLp
  have hv_sq : normSq v = 1 := by
    rw [← eucl_norm_sq]
    have h1 : ‖hM.eigenvectorBasis i‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    change ‖hM.eigenvectorBasis i‖ ^ 2 = 1
    rw [h1, one_pow]
  have hv_dot : dot v (matVec M v) = hM.eigenvalues i := by
    rw [← toEucl_inner]
    change inner ℝ (hM.eigenvectorBasis i) (toEucl (Matrix.mulVec M (hM.eigenvectorBasis i).ofLp)) = _
    rw [hM.mulVec_eigenvectorBasis i]
    have hsmul : toEucl (hM.eigenvalues i • (hM.eigenvectorBasis i).ofLp) =
        hM.eigenvalues i • hM.eigenvectorBasis i := rfl
    rw [hsmul, inner_smul_right, real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i]
    ring
  have hB := hSpec.2.2.2 v
  rw [hv_sq, hv_dot, mul_one, mul_one] at hB
  exact hB

lemma norm_matVec_le {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    norm (matVec M x) ≤ L * norm x := by
  have h0 : 0 < μ := hSpec.1
  have hL : 0 ≤ L := le_trans (le_of_lt h0) hSpec.2.1
  have hsc := spectral_coords hSpec.2.2.1 x
  have hsq : normSq (matVec M x) ≤ (L * norm x) ^ 2 := by
    rw [hsc.2.2, mul_pow, norm_sq x, hsc.1, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have heig := eigenvalue_bounds hSpec i
    have habs : |((isSymm_isHermitian hSpec.2.2.1).eigenvalues i)| ≤ L := by
      rw [abs_le]
      constructor
      · linarith
      · exact heig.2
    have hsq_eig : ((isSymm_isHermitian hSpec.2.2.1).eigenvalues i) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs ((isSymm_isHermitian hSpec.2.2.1).eigenvalues i)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    nlinarith [sq_nonneg (inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl x))]
  calc norm (matVec M x)
      = Real.sqrt (normSq (matVec M x)) := rfl
    _ ≤ Real.sqrt ((L * norm x) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = L * norm x := Real.sqrt_sq (mul_nonneg hL (norm_nonneg x))

/-- Exact inverse operator `M⁻¹` constructed via the spectral decomposition of `M`. -/
noncomputable def Minv {n : ℕ} {M : Mat n} (hSym : isSymm M) (x : Vec n) : Vec n :=
  let hM := isSymm_isHermitian hSym
  let b := hM.eigenvectorBasis
  (∑ i : Fin n, (inner ℝ (b i) (toEucl x) / hM.eigenvalues i) • b i).ofLp

lemma Minv_add {n : ℕ} {M : Mat n} (hSym : isSymm M) (x y : Vec n) :
    Minv hSym (add x y) = add (Minv hSym x) (Minv hSym y) := by
  unfold Minv
  have hinner : ∀ i : Fin n,
      inner ℝ ((isSymm_isHermitian hSym).eigenvectorBasis i) (toEucl (add x y)) =
      inner ℝ ((isSymm_isHermitian hSym).eigenvectorBasis i) (toEucl x) +
      inner ℝ ((isSymm_isHermitian hSym).eigenvectorBasis i) (toEucl y) := by
    intro i
    change inner ℝ (toEucl ((isSymm_isHermitian hSym).eigenvectorBasis i).ofLp) (toEucl (add x y)) =
      inner ℝ (toEucl ((isSymm_isHermitian hSym).eigenvectorBasis i).ofLp) (toEucl x) +
      inner ℝ (toEucl ((isSymm_isHermitian hSym).eigenvectorBasis i).ofLp) (toEucl y)
    rw [toEucl_inner, toEucl_inner, toEucl_inner, dot_add_right]
  simp only [hinner, add_div, add_smul, Finset.sum_add_distrib]
  rfl

lemma Minv_smul {n : ℕ} {M : Mat n} (hSym : isSymm M) (a : ℝ) (x : Vec n) :
    Minv hSym (smul a x) = smul a (Minv hSym x) := by
  unfold Minv
  have hinner : ∀ i : Fin n,
      inner ℝ ((isSymm_isHermitian hSym).eigenvectorBasis i) (toEucl (smul a x)) =
      a * inner ℝ ((isSymm_isHermitian hSym).eigenvectorBasis i) (toEucl x) := by
    intro i
    change inner ℝ (toEucl ((isSymm_isHermitian hSym).eigenvectorBasis i).ofLp) (toEucl (smul a x)) =
      a * inner ℝ (toEucl ((isSymm_isHermitian hSym).eigenvectorBasis i).ofLp) (toEucl x)
    rw [toEucl_inner, toEucl_inner, dot_smul_right]
  simp only [hinner, mul_div_assoc, mul_smul, ← Finset.smul_sum]
  rfl

lemma matVec_Minv {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    matVec M (Minv hSpec.2.2.1 x) = x := by
  let hM := isSymm_isHermitian hSpec.2.2.1
  let b := hM.eigenvectorBasis
  have h_eig_pos : ∀ i, hM.eigenvalues i ≠ 0 := fun i =>
    ne_of_gt (lt_of_lt_of_le hSpec.1 (eigenvalue_bounds hSpec i).1)
  have hM_sum : matVec M (Minv hSpec.2.2.1 x) =
      (∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i).ofLp := by
    ext j
    have hj_lhs : matVec M (Minv hSpec.2.2.1 x) j =
        inner ℝ (toEucl (fun k => M j k)) (toEucl (Minv hSpec.2.2.1 x)) := by
      rw [toEucl_inner]; rfl
    have hj_rhs : (∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i).ofLp j =
        (∑ i : Fin n, inner ℝ (b i) (toEucl x) * (b i).ofLp j) := by
      have hj_e : (∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i).ofLp j =
          dot (fun k => if k = j then (1 : ℝ) else 0) (∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i).ofLp := by
        unfold dot; simp
      rw [hj_e, ← toEucl_inner]
      have hminv_r : toEucl (∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i).ofLp =
          ∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i := rfl
      rw [hminv_r, inner_sum]
      have hdot_e : ∀ i, inner ℝ (toEucl (fun k => if k = j then (1 : ℝ) else 0)) (inner ℝ (b i) (toEucl x) • b i) =
          inner ℝ (b i) (toEucl x) * (b i).ofLp j := by
        intro i
        rw [inner_smul_right]
        have h1 : inner ℝ (toEucl (fun k => if k = j then (1 : ℝ) else 0)) (b i) = (b i).ofLp j := by
          change inner ℝ (toEucl (fun k => if k = j then (1 : ℝ) else 0)) (toEucl (b i).ofLp) = _
          rw [toEucl_inner]; unfold dot; simp
        rw [h1]
      simp_rw [hdot_e]
    rw [hj_lhs]
    have hminv_t : toEucl (Minv hSpec.2.2.1 x) =
        ∑ i : Fin n, (inner ℝ (b i) (toEucl x) / hM.eigenvalues i) • b i := rfl
    rw [hminv_t, inner_sum]
    have hterm : ∀ i : Fin n,
        inner ℝ (toEucl (fun k => M j k)) ((inner ℝ (b i) (toEucl x) / hM.eigenvalues i) • b i) =
        inner ℝ (b i) (toEucl x) * (b i).ofLp j := by
      intro i
      rw [inner_smul_right]
      have hMj : inner ℝ (toEucl (fun k => M j k)) (b i) = hM.eigenvalues i * (b i).ofLp j := by
        change inner ℝ (toEucl (fun k => M j k)) (toEucl (b i).ofLp) = _
        rw [toEucl_inner]
        have h := congrFun (hM.mulVec_eigenvectorBasis i) j
        simpa [dot, Matrix.mulVec, dotProduct] using h
      rw [hMj]
      field_simp [h_eig_pos i]
    simp_rw [hterm]
    exact hj_rhs.symm
  rw [hM_sum]
  have hrep : ∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i = toEucl x := b.sum_repr' (toEucl x)
  rw [hrep]
  rfl

lemma Minv_matVec {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    Minv hSpec.2.2.1 (matVec M x) = x := by
  let hM := isSymm_isHermitian hSpec.2.2.1
  let b := hM.eigenvectorBasis
  have h_eig_pos : ∀ i, hM.eigenvalues i ≠ 0 := fun i =>
    ne_of_gt (lt_of_lt_of_le hSpec.1 (eigenvalue_bounds hSpec i).1)
  have hinner_Mx : ∀ i : Fin n, inner ℝ (b i) (toEucl (matVec M x)) =
      hM.eigenvalues i * inner ℝ (b i) (toEucl x) := by
    intro i
    change inner ℝ (toEucl (b i).ofLp) (toEucl (matVec M x)) = _
    rw [toEucl_inner, dot_matVec_symm hSpec.2.2.1]
    change dot (Matrix.mulVec M (b i).ofLp) x = _
    rw [hM.mulVec_eigenvectorBasis i, ← toEucl_inner]
    have hsmul : toEucl (hM.eigenvalues i • (b i).ofLp) = hM.eigenvalues i • b i := rfl
    rw [hsmul, inner_smul_left, conj_trivial]
  unfold Minv
  dsimp only
  have hsum : ∑ i : Fin n, (inner ℝ (b i) (toEucl (matVec M x)) / hM.eigenvalues i) • b i =
      ∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hinner_Mx i]
    have hdiv : (hM.eigenvalues i * inner ℝ (b i) (toEucl x)) / hM.eigenvalues i =
        inner ℝ (b i) (toEucl x) := by field_simp [h_eig_pos i]
    rw [hdiv]
  exact congrArg WithLp.ofLp (hsum.trans (b.sum_repr' (toEucl x)))

lemma dot_Minv_symm {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x y : Vec n) :
    dot x (Minv hSpec.2.2.1 y) = dot (Minv hSpec.2.2.1 x) y := by
  conv_lhs => rw [← matVec_Minv hSpec x]
  rw [← dot_matVec_symm hSpec.2.2.1, matVec_Minv hSpec y]

noncomputable def Phi {n : ℕ} {M : Mat n} (hSym : isSymm M) (x : Vec n) : ℝ :=
  dot x (Minv hSym x)

lemma Phi_coords {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    let hM := isSymm_isHermitian hSpec.2.2.1
    let b := hM.eigenvectorBasis
    Phi hSpec.2.2.1 x = ∑ i : Fin n, (inner ℝ (b i) (toEucl x)) ^ 2 / hM.eigenvalues i := by
  intro hM b
  unfold Phi Minv
  rw [← toEucl_inner]
  let m := ∑ i : Fin n, (inner ℝ (b i) (toEucl x) / hM.eigenvalues i) • b i
  have hminv : toEucl m.ofLp = m := rfl
  have hrep : toEucl x = ∑ i : Fin n, inner ℝ (b i) (toEucl x) • b i := (b.sum_repr' (toEucl x)).symm
  change inner ℝ (toEucl x) (toEucl m.ofLp) = _
  rw [hminv]
  conv_lhs => arg 2; rw [hrep]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  have hsingle : ∀ j ∈ Finset.univ,
      inner ℝ (inner ℝ (b i) (toEucl x) • b i) ((inner ℝ (b j) (toEucl x) / hM.eigenvalues j) • b j) =
      if j = i then (inner ℝ (b i) (toEucl x)) ^ 2 / hM.eigenvalues i else 0 := by
    intro j _
    rw [inner_smul_left, inner_smul_right, conj_trivial]
    by_cases hji : j = i
    · subst hji
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j]
      simp [sq]; ring
    · have horth : inner ℝ (b j) (b j) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      have h0 : inner ℝ (b j) (b i) = 0 := b.orthonormal.2 hji
      rw [real_inner_comm] at h0
      simp [hji, h0]
  rw [Finset.sum_congr rfl hsingle]
  simp

lemma Phi_bounds {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    (1 / L) * normSq x ≤ Phi hSpec.2.2.1 x ∧ Phi hSpec.2.2.1 x ≤ (1 / μ) * normSq x := by
  have hsc := spectral_coords hSpec.2.2.1 x
  have hphi := Phi_coords hSpec x
  have hμ : 0 < μ := hSpec.1
  have hL : 0 < L := lt_of_lt_of_le hμ hSpec.2.1
  rw [hphi, hsc.1, Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro i _
    have heig := eigenvalue_bounds hSpec i
    have hc_sq : 0 ≤ (inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl x)) ^ 2 :=
      sq_nonneg _
    have hdiv : 1 / L ≤ 1 / (isSymm_isHermitian hSpec.2.2.1).eigenvalues i :=
      one_div_le_one_div_of_le (lt_of_lt_of_le hμ heig.1) heig.2
    simpa only [div_eq_inv_mul, one_div, mul_one] using mul_le_mul_of_nonneg_right hdiv hc_sq
  · apply Finset.sum_le_sum
    intro i _
    have heig := eigenvalue_bounds hSpec i
    have hc_sq : 0 ≤ (inner ℝ ((isSymm_isHermitian hSpec.2.2.1).eigenvectorBasis i) (toEucl x)) ^ 2 :=
      sq_nonneg _
    have hdiv : 1 / (isSymm_isHermitian hSpec.2.2.1).eigenvalues i ≤ 1 / μ :=
      one_div_le_one_div_of_le hμ heig.1
    simpa only [div_eq_inv_mul, one_div, mul_one] using mul_le_mul_of_nonneg_right hdiv hc_sq

lemma norm_Minv_le {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (x : Vec n) :
    norm (Minv hSpec.2.2.1 x) ≤ (1 / μ) * norm x := by
  have hμ : 0 < μ := hSpec.1
  set y := Minv hSpec.2.2.1 x
  have hy : matVec M y = x := matVec_Minv hSpec x
  have hlow : μ * normSq y ≤ dot y (matVec M y) := (hSpec.2.2.2 y).1
  rw [hy] at hlow
  have hcs := le_trans (le_abs_self (dot y x)) (abs_dot_le y x)
  have hnorm : μ * norm y ^ 2 ≤ norm y * norm x := by
    rw [norm_sq y]; exact le_trans hlow hcs
  by_cases hy0 : norm y = 0
  · rw [hy0]; exact mul_nonneg (one_div_nonneg.mpr (le_of_lt hμ)) (norm_nonneg x)
  · have hy_pos : 0 < norm y := lt_of_le_of_ne (norm_nonneg y) (Ne.symm hy0)
    have h1 : μ * norm y ≤ norm x := by nlinarith
    rw [one_div_mul_eq_div, le_div_iff₀ hμ]
    linarith

lemma abs_dot_Minv_le {n : ℕ} {M : Mat n} {μ L : ℝ} (hSpec : hasSpectralBounds M μ L) (u v : Vec n) :
    |dot u (Minv hSpec.2.2.1 v)| ≤ (1 / μ) * norm u * norm v := by
  have h1 := abs_dot_le u (Minv hSpec.2.2.1 v)
  have h2 := norm_Minv_le hSpec v
  have hu : 0 ≤ norm u := norm_nonneg u
  calc |dot u (Minv hSpec.2.2.1 v)|
      ≤ norm u * norm (Minv hSpec.2.2.1 v) := h1
    _ ≤ norm u * ((1 / μ) * norm v) := mul_le_mul_of_nonneg_left h2 hu
    _ = (1 / μ) * norm u * norm v := by ring

end Spectral

end IE43.Proof
