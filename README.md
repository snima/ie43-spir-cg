# IE-43 — Finite-Precision Stability of CG as the Inner Solver in SPIR (Lean 4 Verified)

**Author:** Nima Sahraneshinsamani  
**Target:** `ajt60gaibb/OpenProblemsInNLA` — **IE-43** (*Conjugate gradients as the inner solver in SPIR*, PR `#511`)  
**Reference:** Epperly, Meier & Nakatsukasa (2025 revision, `arXiv:2406.03468v3`, 20 Aug 2025), Algorithm 3, §4.4, and (6.2).

## Summary

We give a self-contained **Telescoping-Lyapunov proof** (no Greenbaum–Strakoš or `[MMS18]` dependency) establishing forward accuracy of ordinary floating-point Hestenes–Stiefel CG from zero as the inner solver in SPIR, **formally verified in Lean 4** (`leanprover/lean4:v4.35.0`, Mathlib-only `Challenge.lean`, zero `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`).

### Main Results

1. **Abstract Inexact-Apply CG Stability (`IE43.ie43_abstract_cg_stability`):**  
   For any symmetric positive definite $M \in \mathbb{R}^{n \times n}$ with eigenvalues in $[\mu, L]$ ($0 < \mu \le L$, $K := L/\mu$), approximate matvec $\|\delta q_j\|_2 \le \varepsilon \|p_j\|_2$, unit roundoff $0 \le u \le \gamma_n$, $\tilde{\varepsilon} := \max(\varepsilon/\mu, u)$, and $k_* := \lceil 12 K \ln(2 K / \tilde{\varepsilon})\rceil$ satisfying
   $$\frac{\varepsilon}{\mu} \le \frac{1}{120 K k_*}, \qquad \gamma_n \le \frac{1}{3000 K^3 k_*^2},$$
   floating-point CG from $\hat{x}_0 = 0$ achieves (at $k_*$ or earlier breakdown $\hat{r}_t = 0$):
   $$\|\hat{x}_{k_*} - M^{-1} c\|_2 \le \left(\frac{35 K^2}{\mu^2}\,\varepsilon + \frac{247 K^3 + 9 k_* K}{\mu}\,u\right)\|c\|_2.$$

2. **SPIR Inner-Solver Corollary (`IE43.ie43_spir_cg_corollary`):**  
   Instantiates $\mu = 1/4$, $L = 105$, $K = 420$ (covering the full distortion range $\eta \le 0.9$, resolving the `cond(M) ≤ 40` note in `arXiv:2406.03468v3` line 1815 where $((1+0.9)/(1-0.9))^2 = 361$) and $\varepsilon = c_{\mathrm{app}}(m,n)\,\kappa_2(A)\,u$ (from Proposition 6.6). Under the Theorem 8.2 hypothesis $n \ge \log(1/(\kappa_2(A) u))$, the $k_* u = O(u \log(1/u))$ term is absorbed into the polynomial dimension factor $c(m,n)$, yielding
   $$\|\hat{x}_{k_*} - M^{-1} c\|_2 \lesssim \kappa_2(A)\,u\,\|c\|_2$$
   within $k_* = O(\log(1/(\kappa_2(A) u))) \le O(\log(1/u))$ steps. (Without $n \ge \log(1/(\kappa_2(A)u))$, the bound carries an explicit $\log(1/u)$ factor in the $u$ term: $O(\kappa_2(A) u + u \log(1/u))$.)

## Verification

| Check | Command | Result |
|---|---|---|
| Full Lean 4 build | `cd lean-ie43 && lake build` | `exit 0` (`3327 jobs`) |
| Boundary, keyword, type-equality & axiom check | `cd lean-ie43 && python3 scripts/check_boundary.py` | `ALL BOUNDARY AND AXIOM CHECKS PASSED` (`Classical.choice`, `Quot.sound`, `propext`) |
| Negative control | `cd lean-ie43 && bash scripts/negative_control.sh` | `PASS` |
| SymPy / exact-rational constant certification | `python3 code/verify_ie43_proof_sympy.py` | `exit 0` |
| Adversarial stress tests (`η = 0.9`, `κ₂(M) = 361`) | `python3 code/adversarial_eta09_test.py` | `330/330 PASS` (`fwd/(κu) ≤ 3.04`, zero drift) |

## Structure

- `lean-ie43/` — Lean 4 formalization (`Challenge.lean`, `Solution.lean`, `Proof/*.lean`, `BLUEPRINT.md`, `scripts/`)
- `proofs/02_ie43_complete_paper_proof.md` — Complete audited paper proof with explicit constants
- `code/` — SymPy/rational certification and adversarial floating-point stress tests

## Paper (PDF)

- `paper/ie43_spir_cg.pdf` — Self-contained 7-page illustrated paper (complete 5-lemma Telescoping-Lyapunov proof, 2D & 3D real-data figures, acyclic TikZ proof DAG, Lean 4 verification table, and human-readable alpine-bowl exposition).
- `paper/ie43_spir_cg.tex` & `paper/generate_figures.py` — Full LaTeX source and reproducible figure script (60-digit `mpmath` diagnostic reference).
