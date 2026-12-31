#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

NEG_FILE=".lake/_negative_control.lean"

# Lean must reject $NEG_FILE because of a type mismatch, not for another reason.
reject() {
  local out
  if out=$(lake env lean "$NEG_FILE" 2>&1); then
    rm -f "$NEG_FILE"; echo "FAIL: $1 was unexpectedly accepted!"; exit 1
  fi
  rm -f "$NEG_FILE"
  if ! grep -qi "type mismatch" <<< "$out"; then
    echo "FAIL: $1 was rejected for another reason:"; echo "$out"; exit 1
  fi
  echo "PASS: $1 rejected by Lean as expected."
}

cat > "$NEG_FILE" << 'EOF'
import Solution

-- Negative control: claim a strictly false tighter bound (zero forward error for all inputs).
-- Lean MUST reject this with a type/proof error.
theorem false_zero_error
    {n : ℕ} (hn : 0 < n) (M : IE43.Mat n) (c : IE43.Vec n) (μ L eps gamma_n u : ℝ)
    (hSpec : IE43.hasSpectralBounds M μ L) (hc : c ≠ 0)
    (heps_nn : 0 ≤ eps) (hu_pos : 0 < u) (hu_le : u ≤ gamma_n)
    (tr : IE43.FPCGTrace M c eps gamma_n u) (k_star : ℕ)
    (hk_def : k_star = Nat.ceil (12 * (L / μ) * Real.log (2 * (L / μ) / max (eps / μ) u)))
    (heps_small : eps / μ ≤ 1 / (120 * (L / μ) * (k_star : ℝ)))
    (hgn_small : gamma_n ≤ 1 / (3000 * (L / μ) ^ 3 * (k_star : ℝ) ^ 2))
    (t : ℕ) (ht_le : t ≤ k_star) (ht_term : t = k_star ∨ tr.r t = 0)
    (ht_nonzero : ∀ j < t, tr.r j ≠ 0) :
    ∀ y_star : IE43.Vec n, IE43.matVec M y_star = c →
      IE43.norm (IE43.sub (tr.x t) y_star) ≤ 0 := by
  intro y_star hy
  exact IE43.Solution.ie43_abstract_cg_stability hn M c μ L eps gamma_n u
    hSpec hc heps_nn hu_pos hu_le tr k_star hk_def heps_small hgn_small t ht_le ht_term ht_nonzero y_star hy
EOF

reject "Zero-error version of the abstract theorem"

cat > "$NEG_FILE" << 'EOF'
import Solution
namespace IE43.NegativeControl
open Spir Matrix

-- Negative control: the 64 x 64 example with zero forward error.
theorem false_example {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 10 ^ 6) (B R : Mat 64)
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
      norm (sub (cg L op c' k).x (M⁻¹ *ᵥ c)) ≤ 0 * norm c := by
  exact Solution.Spir.diagonal_example hb hb' B R sketch qr op apply L c c' input
EOF
reject "Zero-error version of the 64 x 64 example"
