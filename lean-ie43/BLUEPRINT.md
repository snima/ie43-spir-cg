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
