# IE-43 Lean 4 Formalization Blueprint

**Author:** Nima Sahraneshinsamani  
**Toolchain:** `leanprover/lean4:v4.35.0` (Mathlib-only, zero custom axioms)  
**Paper Proof:** [`../proofs/02_ie43_complete_paper_proof.md`](../proofs/02_ie43_complete_paper_proof.md)

## 1-to-1 Map: Paper Proof $\to$ Lean 4

| Paper Proof Component | Lean 4 File | Lean 4 Declaration |
|---|---|---|
| IEEE-754 CG Trace & Spectral Hypotheses | `Challenge.lean` | `IE43.hasSpectralBounds`, `IE43.FPCGTrace` |
| Theorem 1 (Abstract Inexact-Apply CG Stability) | `Challenge.lean` / `Solution.lean` | `IE43.ie43_abstract_cg_stability` |
| Corollary 1 (IE-43 / SPIR with $\eta \le 0.9$) | `Challenge.lean` / `Solution.lean` | `IE43.ie43_spir_cg_corollary` |
| Spectral $M^{-1}$ & $\Phi(v) = v^\top M^{-1} v$ | `Proof/Spectral.lean` | `IE43.Proof.Minv`, `IE43.Proof.Phi`, `Phi_bounds`, `norm_Minv_le` |
| Exact $\delta_\alpha, \delta_\beta$, Lemmas E/B/C/Gap | `Proof/StepIdentities.lean` | `lemmaE_identity`, `lemmaB_dot_r_next_p`, `lemmaB_xi_next`, `lemmaC_j0_identity`, `lemmaC_gen_identity`, `gap_step_identity` |
| Acyclic Induction (A $\to$ E $\to$ B $\to$ C $\to$ D $\to$ Gap) | `Proof/Induction.lean` | `StepInv`, `lemmaA_bounds`, `deltaBeta_bounds`, `lemmaE_contraction`, `lemmaB_xi_bound`, `lemmaC_psi_bound`, `lemmaD_pM_bound`, `x_norm_bootstrap`, `gap_step_bound`, `stepInv_all` |
| Theorem 1 & Corollary 1 Assembly | `Proof/Main.lean` | `ie43_abstract_cg_stability_proved`, `ie43_spir_cg_corollary_proved` |

## Operation-level theorem

Paper proof: [`../proofs/03_operation_level_theorem.md`](../proofs/03_operation_level_theorem.md). The table lists the files in reading order.

| Step | Lean 4 File |
|---|---|
| Statement: rounded dots, products, substitution, Householder loop, CG, step limit | `Challenge.lean` (`IE43.Spir`) |
| Rounded dot products and vector updates | `Proof/RoundedDot.lean` |
| Householder step: vector length, pivot column, later columns | `Proof/Reflector.lean`, `Proof/PivotArithmetic.lean`, `Proof/ColumnArithmetic.lean` |
| Accumulated QR error and backward error of substitution | `Proof/Householder.lean`, `Proof/RowArithmetic.lean` |
| Spectrum of $M$ in $[1/4,105]$ from distortion $0.9$ and the QR error | `Proof/CatalogData.lean`, `Proof/Geometry.lean` |
| Error of the four factors applied separately | `Proof/Kernels.lean`, `Proof/FourFactor.lean` |
| CG with at most $200000n$ steps: energy decrease, drift, residual gap | `Proof/Budget*.lean` |
| CG stopped at $\min(30n,\lceil5040\log(21/u)\rceil)$: perturbed Lanczos matrix and a short polynomial filter | `Proof/Normalized.lean`, `Proof/Commutator.lean`, `Proof/Tridiagonal.lean`, `Proof/Coordinates.lean`, `Proof/Transfer.lean`, `Proof/ShortFilter.lean`, `Proof/CutoffBound.lean` |
| First stop and the combined theorem | `Proof/Algorithm.lean`, `Proof/BudgetUniform.lean`, `Proof/Catalog.lean` |
| Link from `Catalog.ie43_price` to the statement in `Challenge.lean`, the 64 x 64 example, and existence of the QR loop and the solves | `Proof/Bridge.lean` |
| The general form, from standard error bounds | `Proof/Stable.lean` |
| The operation-level hypotheses can be met; fused multiply-add as a special case | `Proof/Realizable.lean` |
