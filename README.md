# IE-43 — Finite-Precision Stability of CG as the Inner Solver in SPIR (Lean 4 Verified)

**Author:** Nima Sahraneshinsamani  
**DOI:** [10.5281/zenodo.25800898](https://doi.org/10.5281/zenodo.25800898)  
**Target:** `ajt60gaibb/OpenProblemsInNLA` — **IE-43** (*Conjugate gradients as the inner solver in SPIR*, PR `#511`)  
**Reference:** Epperly, Meier & Nakatsukasa (2025 revision, `arXiv:2406.03468v3`, 20 Aug 2025), Algorithm 3, §4.4, and (6.2).

## Operation-level theorem (31 December 2026)

`IE43.Spir.cg_inner_solver` in [`lean-ie43/Challenge.lean`](lean-ie43/Challenge.lean) states the inner-solver question directly for rounded arithmetic. The Householder QR loop, both triangular solves, the products with $A$ and $A^\top$, and the CG recurrence are written out operation by operation, with one relative error of size at most $u$ in each operation. The accuracy of the QR factor and of the solves is proved, not assumed. The readable proof is [`proofs/03_operation_level_theorem.md`](proofs/03_operation_level_theorem.md). The Lean proof is in [`lean-ie43/Proof/Bridge.lean`](lean-ie43/Proof/Bridge.lean) and [`lean-ie43/Proof/Catalog.lean`](lean-ie43/Proof/Catalog.lean).

`IE43.Spir.cg_inner_solver_stable` is a more general form. It assumes only standard error bounds: a backward stable QR factor, backward stable triangular solves, and stable products, dots and updates. It does not fix an implementation and has no bound on $d$. Any blocked QR that is backward stable is allowed. The dimension factors of these bounds enter the precision condition and the error bound explicitly.

**Hypotheses of the operation-level form.**

- $A$ is $m\times n$ with full column rank. The sketch has distortion at most $0.9$ on the range of $A$ and $n\le d\le n^3$ rows.
- The stored sketch $B$ satisfies $\|Bx-SAx\|\le b\,u\,s\,\|x\|$, where $s$ bounds $\|A\|_2$. This is the stable sketch application of the catalog entry.
- $P(m,n,b)\,\kappa u\le1$, where $D=31284n^2+264mn+60000n$ and $P=5\cdot10^7D+2m+500(b+600n^5)$.

**Conclusion.** CG from zero, stopped at the first zero residual or at a limit that depends only on $m$, $n$, $\kappa$ and $u$, has nonzero denominators, takes at most $\lceil5040\log(21/u)\rceil$ steps, and satisfies $\|\hat x-M^{-1}c\|_2\le C(m,n)\,\kappa u\,\|c\|_2$ with an explicit polynomial $C$ (`dimError`).

`IE43.Spir.diagonal_example` is the binary64 case $A=I_{64}$, $S=\mathrm{diag}(1/8,15/8,1,\dots,1)$, for which $\kappa_2(M)=225$ without rounding. The earlier corollary does not cover it. The new hypotheses hold, with $P\kappa u<0.78$ for $b\le10^6$, and the theorem gives at most 44000 steps and $\|\hat x-M^{-1}c\|_2\le\|c\|_2/30000$.

**Limits.**

- Each operation has a relative error of at most $u$. Overflow and underflow are not modelled.
- The operation-level form covers the unblocked Householder loop, substitution and left-to-right sums. Fused multiply-add is included as the case with zero product error (`IE43.Realizable.fma_dot`). For blocked QR, use the general form together with a backward error bound for that QR. That bound is not proved here.
- Stability of the sketch application is a hypothesis.
- The constants are very large, and the result is theoretical. In binary64 with $m=n=64$ and $b=0$, the condition holds only for $\kappa$ up to about $1.29$. The polynomial $C$ is far too large to be a useful number there; the $1/30000$ in the example comes from a sharper two-case bound inside the proof (`IE43.Bridge.cg_price`).
- The preprint in `paper/` and the argument in `proofs/02_ie43_complete_paper_proof.md` cover only the earlier results below.
- The Lean statement and proof have not had an independent human review.

The file `lean-ie43/Proof/Realizable.lean` shows that the operation-level hypotheses can always be met, for every admissible $A$, $S$ and $B$.

## Earlier results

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
   within $k_* = O(\log(1/(\kappa_2(A) u))) \le O(\log(1/u))$ steps. This corollary assumes the trace model `FPCGTrace` and the two rounding conditions of item 1. In binary64 those conditions exclude some allowed sketches, such as the example with $\kappa_2(M)=225$ above. (Without $n \ge \log(1/(\kappa_2(A)u))$, the bound carries an explicit $\log(1/u)$ factor in the $u$ term: $O(\kappa_2(A) u + u \log(1/u))$.)

## Verification

| Check | Command | Result |
|---|---|---|
| Full Lean 4 build | `cd lean-ie43 && lake build` | `exit 0` (`3358 jobs`) |
| Boundary, keyword, type-equality & axiom check | `cd lean-ie43 && python3 scripts/check_boundary.py` | `ALL BOUNDARY AND AXIOM CHECKS PASSED` (`Classical.choice`, `Quot.sound`, `propext`) |
| Negative controls (two false statements) | `cd lean-ie43 && bash scripts/negative_control.sh` | `PASS` |
| Kernel replay, one module at a time | `cd lean-ie43 && lake env leanchecker <module>` | `exit 0` for all 37 modules |
| SymPy / exact-rational constant certification | `python3 code/verify_ie43_proof_sympy.py` | `exit 0` |
| Adversarial stress tests (`η = 0.9`, `κ₂(M) = 361`) | `python3 code/adversarial_eta09_test.py` | `330/330 PASS` (`fwd/(κu) ≤ 3.04`, zero drift) |

## Structure

- `lean-ie43/` — Lean 4 formalization (`Challenge.lean`, `Solution.lean`, `Proof/*.lean`, `BLUEPRINT.md`, `scripts/`)
- `proofs/02_ie43_complete_paper_proof.md` — Complete audited paper proof with explicit constants
- `proofs/03_operation_level_theorem.md` — Proof of the operation-level theorem and its general form
- `code/` — SymPy/rational certification and adversarial floating-point stress tests

## Paper (PDF)

- `paper/ie43_spir_cg.pdf` — PDF version of the proof.
- `paper/ie43_spir_cg.tex` & `paper/generate_figures.py` — LaTeX source and figure script.
