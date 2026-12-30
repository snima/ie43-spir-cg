#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

NEG_FILE=".lake/_negative_control.lean"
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

if lake env lean "$NEG_FILE" >/dev/null 2>&1; then
  rm -f "$NEG_FILE"
  echo "FAIL: Negative control was unexpectedly accepted!"
  exit 1
else
  rm -f "$NEG_FILE"
  echo "PASS: Negative control rejected by Lean as expected."
fi
