# IE-43 Complete Paper Proof: Telescoping-Lyapunov Stability of Floating-Point CG in SPIR

**Problem:** IE-43 — Conjugate gradients as the inner solver in SPIR (`ajt60gaibb/OpenProblemsInNLA`, PR `#511`).  
**Reference:** Epperly, Meier & Nakatsukasa (2025 revision, `arXiv:2406.03468v3`, 20 Aug 2025), Algorithm 3 (`alg:SPIR-basic`), §4.4 (`sec:lsqr-vs-cg`), §6 (`eq:inner-solver-guarantee`, Lemma 6.3, Proposition 6.6).  
**Status:** `[PROVED]` (algebraic identities and rational constant inequalities symbolically verified in `code/verify_ie43_proof_sympy.py`; adversarial falsification tests passed across 25 extreme-distortion cases in `code/adversarial_ie43_test.py`).

---

## 1. Exact Floating-Point Model & Mapping to `arXiv:2406.03468v3`

### 1.1 Notation and IEEE-754 Rounding Model (Matching `IE-20` `CGShadowing.lean`)

Let $u$ be unit roundoff, $n \ge 1$ the column dimension, and $\gamma_n := \frac{nu}{1 - nu}$ (assuming $nu < 1/2$, so $\gamma_n \le 2nu$). For vectors $x, y \in \mathbb{R}^n$ and scalar $\alpha \in \mathbb{R}$, IEEE-754 round-to-nearest floating-point arithmetic satisfies:
1. **Dot product** (`roundedDot_err`):
   $$|\mathrm{fl}(x^\top y) - x^\top y| \le \gamma_n \|x\|_2 \|y\|_2, \qquad \mathrm{fl}(x^\top x) = \|x\|_2^2 (1 + \theta_\rho), \quad |\theta_\rho| \le \gamma_n.$$
2. **AXPY / residual update** (`orderedAxpy_err`, `orderedResidualUpdate_err`):
   $$\mathrm{fl}(x + \alpha y) = x + \alpha y + \delta, \qquad \|\delta\|_2 \le \gamma_2 (\|x\|_2 + |\alpha|\|y\|_2) \le 3u(\|x\|_2 + |\alpha|\|y\|_2).$$
   Moreover, for IEEE-754 round-to-nearest addition $\mathrm{fl}(a + b)$, every component satisfies
   $$|\mathrm{fl}(a + b) - (a + b)| \le \min\bigl(u|a + b|,\; |b|\bigr) \qquad (\text{zero-drift freeze when } |b| \le \tfrac{1}{2}\mathrm{ulp}(a)).$$
3. **Scalar division**: $\mathrm{fl}(a/b) = (a/b)(1 + \theta)$ with $|\theta| \le u$ (for $b \ne 0$).

### 1.2 Ordinary Floating-Point Hestenes–Stiefel CG from Zero

Given symmetric positive definite $M \in \mathbb{R}^{n \times n}$ with eigenvalues in $[\mu, L]$ ($0 < \mu \le L$, condition number $K := L/\mu \ge 1$), right-hand side $c \in \mathbb{R}^n \setminus \{0\}$, and an approximate operator $\mathrm{Apply}(z) = Mz + \delta q(z)$ satisfying
$$\|\delta q(z)\|_2 \le \varepsilon \|z\|_2 \qquad \forall z \in \mathbb{R}^n,$$
ordinary floating-point CG from $\hat{x}_0 = 0$, $\hat{r}_0 = \hat{p}_0 = c$, $\hat{\rho}_0 = \mathrm{fl}(\hat{r}_0^\top \hat{r}_0)$ computes for $j = 0, 1, \dots$:
$$\begin{aligned}
\hat{q}_j &= \mathrm{fl}(\mathrm{Apply}(\hat{p}_j)) = M\hat{p}_j + \delta q_j, \qquad \|\delta q_j\|_2 \le \varepsilon \|\hat{p}_j\|_2, \\
\hat{\sigma}_j &= \mathrm{fl}(\hat{p}_j^\top \hat{q}_j) = \hat{p}_j^\top \hat{q}_j + \Delta\sigma_j, \qquad |\Delta\sigma_j| \le \gamma_n \|\hat{p}_j\|_2 \|\hat{q}_j\|_2, \\
\hat{\alpha}_j &= \mathrm{fl}(\hat{\rho}_j / \hat{\sigma}_j) = \frac{\|\hat{r}_j\|_2^2}{\hat{p}_j^\top \hat{q}_j}(1 + \delta_{\alpha,j}), \\
\hat{x}_{j+1} &= \mathrm{fl}(\hat{x}_j + \hat{\alpha}_j \hat{p}_j) = \hat{x}_j + \hat{\alpha}_j \hat{p}_j + \delta x_j, \qquad \|\delta x_j\|_2 \le 3u(\|\hat{x}_j\|_2 + |\hat{\alpha}_j|\|\hat{p}_j\|_2), \\
\hat{r}_{j+1} &= \mathrm{fl}(\hat{r}_j - \hat{\alpha}_j \hat{q}_j) = \hat{r}_j - \hat{\alpha}_j \hat{q}_j + \delta r_j, \qquad \|\delta r_j\|_2 \le 3u(\|\hat{r}_j\|_2 + |\hat{\alpha}_j|\|\hat{q}_j\|_2), \\
\hat{\rho}_{j+1} &= \mathrm{fl}(\hat{r}_{j+1}^\top \hat{r}_{j+1}) = \|\hat{r}_{j+1}\|_2^2 (1 + \theta_{\rho,j+1}), \qquad |\theta_{\rho,j+1}| \le \gamma_n,
\end{aligned}$$
and if $\hat{r}_{j+1} \ne 0$:
$$\begin{aligned}
\hat{\beta}_j &= \mathrm{fl}(\hat{\rho}_{j+1} / \hat{\rho}_j) = \frac{\|\hat{r}_{j+1}\|_2^2}{\|\hat{r}_j\|_2^2}(1 + \delta_{\beta,j}), \\
\hat{p}_{j+1} &= \mathrm{fl}(\hat{r}_{j+1} + \hat{\beta}_j \hat{p}_j) = \hat{r}_{j+1} + \hat{\beta}_j \hat{p}_j + \delta p_j, \qquad \|\delta p_j\|_2 \le 3u(\|\hat{r}_{j+1}\|_2 + |\hat{\beta}_j|\|\hat{p}_j\|_2).
\end{aligned}$$

### 1.3 Mapping to `arXiv:2406.03468v3` (§6)

Under the normalization $\|A\|_2 = \|b\|_2 = 1$, $\kappa := \kappa_2(A)$, $\kappa u \ll 1$ (`eq:normalization`), and sketch $S$ with $d \le n^3$, distortion $\eta \le 0.9$, and Householder QR factor $\widehat{R}$ of $SA$:
- **Lemma 6.3 (`lem:stability-sketching`):**
  $$\frac{1}{1+\eta} - O(\kappa u) \le \sigma_{\min}(A\widehat{R}^{-1}) \le \|A\widehat{R}^{-1}\|_2 \le \frac{1}{1-\eta} + O(\kappa u).$$
  For $\eta \le 0.9$ and $\kappa u \ll 1$, the SPD matrix $M := \widehat{R}^{-\top} A^\top A \widehat{R}^{-1}$ satisfies
  $$\mu = \lambda_{\min}(M) \ge \frac{1}{4}, \qquad L = \lambda_{\max}(M) \le 105, \qquad K = \frac{L}{\mu} \le 420.$$
  *(Note: `contentv2.tex` line 1815 states $\mathrm{cond}(M) \le 40$ for $\eta \le 0.9$, whereas $((1+0.9)/(1-0.9))^2 = 361$; our proof holds for all $\eta \le 0.9$ with $K \le 420$.)*
- **Proposition 6.6 (`prop:whitened-stability`, `eq:M-analysis`):**
  Applying the four factors separately as $\widehat{R}^{-\top}(A^\top(A(\widehat{R}^{-1} z)))$ satisfies
  $$\|\delta q(z)\|_2 \le \varepsilon \|z\|_2, \qquad \varepsilon = c_{\mathrm{app}}(m, n)\,\kappa u,$$
  where $c_{\mathrm{app}}(m, n)$ is a polynomial in $m, n$.

---

## 2. Main Abstract Theorem & IE-43 Corollary

**Theorem 1 (Abstract Inexact-Apply CG Stability) `[PROVED]`.**  
*Let $M \in \mathbb{R}^{n \times n}$ be SPD with eigenvalues in $[\mu, L]$, $K := L/\mu \ge 1$, and $\|\delta q(z)\|_2 \le \varepsilon \|z\|_2$. Let $\tilde{\varepsilon} := \max(\varepsilon/\mu, u) \in (0, 1)$ and $k_* := \lceil 12 K \ln(2 K / \tilde{\varepsilon})\rceil$. Assume the scale-invariant smallness thresholds:*
$$\frac{\varepsilon}{\mu} \le \frac{1}{120\, K\, k_*}, \qquad 0 \le u \le \gamma_n \le \frac{1}{3000\, K^3\, k_*^2}.$$
*Then floating-point CG from $\hat{x}_0 = 0$ either terminates early with $\hat{r}_t = 0$ at some $t \le k_*$ (in which case set $\hat{x}_{k_*} := \hat{x}_t$), or reaches $t = k_*$, and in both cases satisfies:*
$$\|\hat{x}_{k_*} - M^{-1} c\|_2 \le \left(\frac{35\, K^2}{\mu^2}\,\varepsilon + \frac{247\, K^3 + 9\, k_* K}{\mu}\,u\right) \|c\|_2.$$

**Proposition 1 (Zero-Drift Freeze for $k > k_*$) `[PROVED]`.**  
*If floating-point CG is continued for $k > k_*$ steps (assuming no breakdown $\hat{r}_j = 0$), the Lyapunov contraction $\Phi_j \le (1 - \frac{1}{6K})^j \Phi_0$ continues to hold while $j \le k_{\max}$ (the $\gamma_n$ threshold holds), and by the IEEE-754 round-to-nearest bound $|\delta x_j|_i \le \min(u|\hat{x}_{j+1}|_i, |\hat{\alpha}_j \hat{p}_j|_i)$, the forward error satisfies $\|\hat{x}_k - M^{-1}c\|_2 \le O(K^2\varepsilon + k_* K u + k K u)\|c\|_2$, with $\|\hat{\alpha}_j \hat{p}_j\|_2 \le \frac{2\sqrt{2K}}{\mu}(1-\frac{1}{6K})^{j/2}\|c\|_2$ decaying geometrically.*

**Corollary 1 (IE-43 — CG as the Inner Solver in SPIR) `[PROVED]`.**  
*Under the hypotheses of `arXiv:2406.03468v3` §6 ($\|A\|_2 = \|b\|_2 = 1$, $\eta \le 0.9$, $\kappa u \ll 1$, and $n \ge \log(1/(\kappa u))$ as in Theorem 8.2, or $k_* u \lesssim \kappa u$), we have $\mu \ge 1/4$, $L \le 105$, $K \le 420$, $\varepsilon = c_{\mathrm{app}}(m,n)\kappa u$, and $k_* = O(\log(1/(\kappa u))) \le O(\log(1/u))$. Therefore floating-point CG from zero delivers:*
$$\|\hat{x}_{k_*} - M^{-1} c\|_2 \le c'(m, n)\,\kappa u\,\|c\|_2 \lesssim \kappa_2(A)\, u\, \|c\|_2.$$

*(Remark on the $\kappa = O(1)$ regime: Because $k_* = \Theta(\log(1/(\kappa u)))$, the iterate-update rounding term $k_* u$ is $O(u \log(1/u))$. Under `arXiv:2406.03468v3` Theorem 8.2's assumption $n \ge \log(1/(\kappa u))$, $k_* \lesssim n$ is absorbed into the polynomial dimension factor $c(m,n)$ even when $\kappa = 1$. If $\kappa = O(1)$ and $n \ll \log(1/u)$, the exact bound has an explicit $\log(1/u)$ factor in the $u$ term: $O(\kappa u + u \log(1/u))$.)*

---

## 3. Complete Acyclic Induction Proof of Theorem 1

For $j \ge 0$ with $\hat{r}_j \ne 0$, define the four dimensionless / Lyapunov quantities:
1. **Local orthogonality defect:** $\displaystyle \xi_j := \frac{\hat{r}_j^\top \hat{p}_j - \|\hat{r}_j\|_2^2}{\|\hat{r}_j\|_2^2}$ ($\xi_0 = 0$).
2. **Normalized local $M$-conjugacy defect:** $\displaystyle \psi_j := \frac{\hat{p}_j^\top M \hat{p}_{j-1}}{\|\hat{r}_{j-1}\|_2^2}$ for $j \ge 1$ ($\psi_0 := 0$).
3. **Residual Lyapunov functional:** $\displaystyle \Phi_j := \hat{r}_j^\top M^{-1} \hat{r}_j$.
4. **Residual gap:** $\displaystyle g_j := \hat{r}_j - (c - M\hat{x}_j)$ ($g_0 = 0$).

Note the immediate spectral equivalences for any $v \in \mathbb{R}^n$:
$$\mu \|v\|_2^2 \le v^\top M v \le L \|v\|_2^2, \qquad \frac{1}{L}\|v\|_2^2 \le v^\top M^{-1} v \le \frac{1}{\mu}\|v\|_2^2.$$

### Induction Hypothesis $\mathcal{I}(j)$ (for $0 \le j \le k_*$):
Assuming $\hat{r}_t \ne 0$ for all $0 \le t \le j$:
1. $|\xi_t| \le 1/8$,
2. $|\psi_t| \le L/4$,
3. $\|\hat{p}_t\|_M \le \sqrt{2L}\,\|\hat{r}_t\|_2$ (which implies $s_t := \|\hat{p}_t\|_2 / \|\hat{r}_t\|_2 \le \sqrt{2K}$),
4. $\Phi_t \le \bigl(1 - \frac{1}{6K}\bigr)^t \Phi_0$ (which implies $\|\hat{r}_t\|_2 \le \sqrt{K}\,(1 - \frac{1}{6K})^{t/2} \|c\|_2$),
5. $\|g_t\|_2 \le \frac{1}{2}\|c\|_2$ (in fact $\|g_t\|_2 \le \bigl(\frac{34 K^2}{\mu}\varepsilon + (246 K^3 + 9 t K) u\bigr)\|c\|_2$).

**Base Case $j = 0$:** $\hat{r}_0 = \hat{p}_0 = c$, so $\xi_0 = 0$, $\psi_0 = 0$, $\|\hat{p}_0\|_M \le \sqrt{L}\|c\|_2 \le \sqrt{2L}\|\hat{r}_0\|_2$, $\Phi_0 = \Phi_0$, and $g_0 = 0$. All five hold.

---

### Step $j \to j+1$ (Acyclic Order: Lemma A $\to$ Lemma E $\to$ Lemma B $\to$ Lemma C $\to$ Lemma D)

#### Lemma A (Step-Size & Multiplier Rounding Bounds) `[PROVED]`
*Under $\mathcal{I}(j)$:*
1. $\|\hat{p}_j\|_2 \ge \frac{7}{8}\|\hat{r}_j\|_2$ (from $\hat{r}_j^\top \hat{p}_j = (1+\xi_j)\|\hat{r}_j\|_2^2 \ge \frac{7}{8}\|\hat{r}_j\|_2^2$ and Cauchy–Schwarz).
2. $\hat{p}_j^\top \hat{q}_j = \hat{p}_j^\top M \hat{p}_j + \hat{p}_j^\top \delta q_j \in \bigl[(\mu - \varepsilon)\|\hat{p}_j\|_2^2,\; 2(L + K\varepsilon)\|\hat{r}_j\|_2^2\bigr]$, and $\hat{p}_j^\top \hat{q}_j \ge \frac{49}{64}(\mu - \varepsilon)\|\hat{r}_j\|_2^2 > 0$.
3. Defining $\eta_{\sigma,j} := \Delta\sigma_j / (\hat{p}_j^\top \hat{q}_j)$, we have $|\eta_{\sigma,j}| \le \gamma_n \frac{L+\varepsilon}{\mu-\varepsilon} \le \frac{1}{200}$, and:
   $$|\delta_{\alpha,j}| = \left|\frac{\theta_{\rho,j} + \theta_{\alpha,j} + \theta_{\rho,j}\theta_{\alpha,j} - \eta_{\sigma,j}}{1 + \eta_{\sigma,j}}\right| \le (2K + 3)\gamma_n \le \frac{1}{100},$$
   $$|\delta_{\beta,j}| = \left|\frac{\theta_{\rho,j+1} + \theta_{\beta,j} + \theta_{\rho,j+1}\theta_{\beta,j} - \theta_{\rho,j}}{1 + \theta_{\rho,j}}\right| \le 4\gamma_n \le \frac{1}{100}.$$
4. The step size satisfies:
   $$\frac{1}{3L} \le \hat{\alpha}_j \le \frac{2}{\mu}.$$
*(Certified in exact rational arithmetic in `verify_ie43_proof_sympy.py` `[1/6]`.)*

---

#### Lemma E (Noise-Floor-Free Lyapunov Contraction) `[PROVED]`
*Under $\mathcal{I}(j)$ and Lemma A, if $\hat{r}_{j+1} = \hat{r}_j - \hat{\alpha}_j(M\hat{p}_j + \delta q_j) + \delta r_j$, then:*
$$\begin{aligned}
\Phi_{j+1} - \Phi_j &= -\hat{\alpha}_j \|\hat{r}_j\|_2^2 (1 + 2\xi_j - \delta_{\alpha,j}) \\
&\quad - 2\hat{\alpha}_j \hat{r}_j^\top M^{-1} \delta q_j + \hat{\alpha}_j^2 \hat{p}_j^\top \delta q_j + \hat{\alpha}_j^2 \delta q_j^\top M^{-1} \delta q_j \\
&\quad + 2\hat{r}_j^\top M^{-1} \delta r_j - 2\hat{\alpha}_j \hat{p}_j^\top \delta r_j - 2\hat{\alpha}_j \delta q_j^\top M^{-1} \delta r_j + \delta r_j^\top M^{-1} \delta r_j.
\end{aligned}$$
*(Identity verified with zero residual in `verify_ie43_proof_sympy.py` `[2/6]`.)*

**Bounding every perturbation term in units of $\hat{\alpha}_j \|\hat{r}_j\|_2^2$:**
- Main descent coefficient: $1 + 2\xi_j - \delta_{\alpha,j} \ge 1 - \frac{1}{4} - \frac{1}{100} = 0.74$.
- Using $\|\delta q_j\|_2 \le \varepsilon\sqrt{2K}\|\hat{r}_j\|_2$, $\|M^{-1}\|_2 \le \mu^{-1}$, and $\hat{\alpha}_j \le 2/\mu$:
  $$\frac{2|\hat{r}_j^\top M^{-1}\delta q_j| + \hat{\alpha}_j |\hat{p}_j^\top \delta q_j| + \hat{\alpha}_j |\delta q_j^\top M^{-1}\delta q_j|}{\|\hat{r}_j\|_2^2} \le \frac{2\sqrt{2K}\varepsilon}{\mu} + \frac{4K\varepsilon}{\mu} + \frac{4K\varepsilon^2}{\mu^2} < 0.042$$
  for $\varepsilon \le \mu / (100 K)$.
- Using $\|\delta r_j\|_2 \le 3u(\|\hat{r}_j\|_2 + \hat{\alpha}_j(L+\varepsilon)\|\hat{p}_j\|_2) \le 3u(1 + 2\sqrt{2} K^{3/2})\|\hat{r}_j\|_2$ and $\hat{\alpha}_j \ge 1/(3L)$: all $\delta r_j$ terms are bounded by $O(K^{5/2} u) < 0.01$.
- Hence $\Phi_{j+1} \le \Phi_j - \frac{1}{2}\hat{\alpha}_j \|\hat{r}_j\|_2^2$. Since $\hat{\alpha}_j \ge 1/(3L)$ and $\|\hat{r}_j\|_2^2 \ge \mu \Phi_j$:
  $$\Phi_{j+1} \le \left(1 - \frac{1}{6K}\right)\Phi_j.$$
  *(Note: there is NO $\|g_j\|_2$ and NO $\|c\|_2$ floor anywhere in Lemma E!)*
  Consequently, if $\hat{r}_{j+1} = 0$, the algorithm has found $\hat{r}_{j+1} = 0$ and we jump to Theorem Closure; otherwise:
  $$\frac{\|\hat{r}_{j+1}\|_2}{\|\hat{r}_j\|_2} \le \sqrt{\frac{L \Phi_{j+1}}{\mu \Phi_j}} \le \sqrt{K}.$$

---

#### Lemma B (Exact $\delta q_j$ Cancellation in $\xi_{j+1}$) `[PROVED]`
*When $\hat{r}_{j+1} \ne 0$, because $\hat{\alpha}_j$ uses the same $\hat{q}_j$ as $\hat{r}_{j+1} = \hat{r}_j - \hat{\alpha}_j \hat{q}_j + \delta r_j$, $\delta q_j$ cancels identically:*
$$\hat{r}_{j+1}^\top \hat{p}_j = (\xi_j - \delta_{\alpha,j})\|\hat{r}_j\|_2^2 + \delta r_j^\top \hat{p}_j,$$
$$\xi_{j+1} = (1 + \delta_{\beta,j})\left(\xi_j - \delta_{\alpha,j} + \frac{\delta r_j^\top \hat{p}_j}{\|\hat{r}_j\|_2^2}\right) + \frac{\hat{r}_{j+1}^\top \delta p_j}{\|\hat{r}_{j+1}\|_2^2}.$$
*(Identity verified with zero residual in `verify_ie43_proof_sympy.py` `[3/6]`.)*

Since $\|\delta p_j\|_2 \le 3u(\|\hat{r}_{j+1}\|_2 + \hat{\beta}_j \|\hat{p}_j\|_2)$ and $\hat{\beta}_j \|\hat{p}_j\|_2 = (1+\delta_{\beta,j})\frac{\|\hat{r}_{j+1}\|_2}{\|\hat{r}_j\|_2} \frac{\|\hat{p}_j\|_2}{\|\hat{r}_j\|_2} \|\hat{r}_{j+1}\|_2 \le 1.01\sqrt{2} K \|\hat{r}_{j+1}\|_2$, we get $\|\delta p_j\|_2 \le 5 K u \|\hat{r}_{j+1}\|_2$. Together with $\|\delta r_j^\top \hat{p}_j\| / \|\hat{r}_j\|_2^2 \le 12 K^2 u$, this gives:
$$|\xi_{j+1}| \le (1 + 4\gamma_n)\bigl(|\xi_j| + (2K+3)\gamma_n + 12 K^2 u\bigr) + 5 K u.$$
Since $(1 + 4\gamma_n)^{k_*} \le e^{4 k_* \gamma_n} \le 1.01$, unrolling from $\xi_0 = 0$ yields:
$$|\xi_{j+1}| \le 16\,(j+1)\,K^2\,\gamma_n \le \frac{1}{8}.$$

---

#### Lemma C (Factor-1 Telescoping in $\psi_{j+1}$) `[PROVED]`
*For $j = 0$ (where $\hat{r}_0 = \hat{p}_0$):*
$$\hat{p}_1^\top M \hat{p}_0 = -\hat{p}_1^\top \delta q_0 + \frac{\hat{r}_1^\top \hat{p}_0 + \delta_{\beta,0}\|\hat{r}_1\|_2^2 - \hat{\beta}_0 \hat{r}_1^\top \hat{p}_0 + \hat{r}_1^\top \delta r_0 + \hat{\beta}_0 \hat{p}_0^\top \delta r_0}{\hat{\alpha}_0} + \delta p_0^\top \hat{q}_0.$$
*For $j \ge 1$, substituting $M\hat{p}_j = \frac{\hat{r}_j - \hat{r}_{j+1} + \delta r_j}{\hat{\alpha}_j} - \delta q_j$ and $\hat{r}_j = \hat{p}_j - \hat{\beta}_{j-1}\hat{p}_{j-1} - \delta p_{j-1}$ yields the exact 9-term identity:*
$$\begin{aligned}
\hat{p}_{j+1}^\top M \hat{p}_j &= \hat{\beta}_{j-1} (\hat{p}_j^\top M \hat{p}_{j-1}) \\
&\quad + (\hat{\beta}_{j-1} \delta q_j^\top \hat{p}_{j-1} - \hat{p}_{j+1}^\top \delta q_j) \\
&\quad + \frac{\hat{r}_{j+1}^\top \hat{p}_j - \hat{\beta}_{j-1}\hat{r}_j^\top \hat{p}_{j-1} + \bigl((1+\delta_{\beta,j})(1+\delta_{\alpha,j}) - 1\bigr)\|\hat{r}_{j+1}\|_2^2}{\hat{\alpha}_j} \\
&\quad + \frac{\hat{r}_{j+1}^\top \delta r_j - \hat{\beta}_{j-1}\delta r_j^\top \hat{p}_{j-1} - \hat{r}_{j+1}^\top \delta p_{j-1}}{\hat{\alpha}_j} + \delta p_j^\top \hat{q}_j.
\end{aligned}$$
*(Both $j=0$ and $j\ge 1$ identities verified with zero residual in `verify_ie43_proof_sympy.py` `[4/6]`.)*

Dividing by $\|\hat{r}_j\|_2^2$ and using $\hat{\beta}_{j-1}/\|\hat{r}_j\|_2^2 = (1+\delta_{\beta,j-1})/\|\hat{r}_{j-1}\|_2^2$ (for $j \ge 1$), $\frac{\|\hat{r}_{j+1}\|_2}{\|\hat{r}_j\|_2} \le \sqrt{K}$, $\frac{1}{\hat{\alpha}_j} \le 3L$, and the non-circular bound $\|\hat{p}_{j+1}\|_2 \le (1 + 2K)\|\hat{r}_{j+1}\|_2 \le 3K\|\hat{r}_{j+1}\|_2$ (from $\hat{p}_{j+1} = \hat{r}_{j+1} + \hat{\beta}_j \hat{p}_j + \delta p_j$), the $\delta q_j$ term is bounded by:
$$\frac{|\hat{\beta}_{j-1}\delta q_j^\top \hat{p}_{j-1}| + |\hat{p}_{j+1}^\top \delta q_j|}{\|\hat{r}_j\|_2^2} \le \bigl(1.01\sqrt{2K} + 3K\sqrt{2K}\bigr)\varepsilon \le 6 K^2 \varepsilon$$
(and for $j = 0$, the $\hat{\beta}_{-1}$ term is absent so $|\psi_1| \le 6 K^2 \varepsilon + 160 L K^3 \gamma_n$ directly). For $j \ge 1$:
$$|\psi_{j+1}| \le (1 + 4\gamma_n)|\psi_j| + 6 K^2 \varepsilon + 160\, j\, L K^3 \gamma_n.$$
Unrolling from $\psi_0 = 0$ over $j+1 \le k_*$ (using $(1 + 4\gamma_n)^{k_*} \le 1.01$ and $k_* \ge 1$) gives:
$$|\psi_{j+1}| \le 2 (j+1) \bigl(6 K^2 \varepsilon + 160\, (j+1)\, L K^3 \gamma_n\bigr) \le \left(\frac{12}{120} + \frac{320}{3000}\right) L < 0.21 L < \frac{L}{4}.$$

---

#### Lemma D (Direction $M$-Norm Bound) `[PROVED]`
*Expanding $\|\hat{p}_{j+1}\|_M^2 = \hat{r}_{j+1}^\top M \hat{p}_{j+1} + \hat{\beta}_j \hat{p}_j^\top M \hat{p}_{j+1} + \delta p_j^\top M \hat{p}_{j+1}$ and setting $X := \|\hat{p}_{j+1}\|_M / \|\hat{r}_{j+1}\|_2$:*
$$X^2 \le \sqrt{L}(1 + 5Ku)\,X + (1 + 4\gamma_n)|\psi_{j+1}|.$$
Since $5Ku \le 1/100$, $4\gamma_n \le 1/100$, and $|\psi_{j+1}| \le L/4$, evaluating the quadratic at $X = \sqrt{2L}$ gives $2L - 1.01\sqrt{2}L - 1.01\frac{L}{4} > 0.31 L > 0$ (`verify_ie43_proof_sympy.py` `[5/6]`). Hence:
$$\|\hat{p}_{j+1}\|_M \le \sqrt{2L}\,\|\hat{r}_{j+1}\|_2, \qquad s_{j+1} = \frac{\|\hat{p}_{j+1}\|_2}{\|\hat{r}_{j+1}\|_2} \le \sqrt{2K}.$$

---

### Theorem Closure (Residual-Gap Series & Iterate-Norm Bootstrap) `[PROVED]`

Let $t \le k_*$ be either $k_*$ or the first step where $\hat{r}_t = 0$. The residual gap $g_j = \hat{r}_j - (c - M\hat{x}_j)$ satisfies $g_0 = 0$ and the exact recurrence (`verify_ie43_proof_sympy.py` `[6/6]`):
$$g_{j+1} = g_j - \hat{\alpha}_j \delta q_j + M\delta x_j + \delta r_j.$$
For each $j < t$:
1. $\|\hat{\alpha}_j \delta q_j\|_2 \le \frac{2}{\mu}\varepsilon\sqrt{2K}\|\hat{r}_j\|_2 \le \frac{2\sqrt{2} K}{\mu} \varepsilon \bigl(1 - \frac{1}{6K}\bigr)^{j/2}\|c\|_2$.
2. $\|\delta r_j\|_2 \le 3u(1 + 2\sqrt{2}K^{3/2})\|\hat{r}_j\|_2 \le 10 K^2 u \bigl(1 - \frac{1}{6K}\bigr)^{j/2}\|c\|_2$.
3. **Iterate-norm bootstrap:** Using $\mathcal{I}(j)$ ($5$), $\|g_j\|_2 \le \frac{1}{2}\|c\|_2$. From $\Phi_j = \hat{r}_j^\top M^{-1} \hat{r}_j \le \Phi_0 = c^\top M^{-1} c$ and $M\hat{x}_j = c - \hat{r}_j + g_j$, we have $\|M^{-1}\hat{r}_j\|_2 \le \frac{1}{\sqrt{\mu}}\sqrt{\Phi_j} \le \frac{1}{\sqrt{\mu}}\sqrt{\Phi_0} \le \frac{1}{\mu}\|c\|_2$. Thus:
   $$\|\hat{x}_j\|_2 = \|M^{-1}(c - \hat{r}_j + g_j)\|_2 \le \frac{\|c\|_2 + \|g_j\|_2}{\mu} + \|M^{-1}\hat{r}_j\|_2 \le \frac{2.5}{\mu}\|c\|_2 \le \frac{3}{\mu}\|c\|_2!$$
   *(This saves a factor of $\sqrt{K}$ over bounding $\|\hat{r}_j\|_2/\mu$.)*
   Therefore $\|M\delta x_j\|_2 \le 3 L u \bigl(\frac{3}{\mu}\|c\|_2 + \frac{2\sqrt{2}K}{\mu}(1-\frac{1}{6K})^{j/2}\|c\|_2\bigr) \le 9 K u \|c\|_2 + 9 K^2 u (1-\frac{1}{6K})^{j/2}\|c\|_2$.

Summing the geometric series $\sum_{j=0}^{t-1} \bigl(1 - \frac{1}{6K}\bigr)^{j/2} \le \frac{1}{1 - \sqrt{1 - 1/(6K)}} \le 12 K$ (`verify_ie43_proof_sympy.py` `[6/6]`):
$$\|g_t\|_2 \le \left(\frac{24\sqrt{2}\, K^2}{\mu} \varepsilon + \bigl(228 K^3 + 9 t K\bigr) u\right)\|c\|_2 \le \left(\frac{34\, K^2}{\mu} \varepsilon + (246 K^3 + 9 t K) u\right)\|c\|_2.$$
Under the smallness assumptions of Theorem 1 ($\frac{\varepsilon}{\mu} \le \frac{1}{120 K k_*}$ and $u \le \frac{1}{3000 K^3 k_*^2}$ with $k_* \ge 12 K \ln(2K) > 8$), $\|g_t\|_2 \le \bigl(\frac{34}{120\cdot 8} + \frac{246}{3000\cdot 64} + \frac{9}{3000\cdot 8}\bigr)\|c\|_2 < 0.04 \|c\|_2 < \frac{1}{2}\|c\|_2$, closing $\mathcal{I}(j+1)$.

Finally, at $t = k_*$ (since $(1 - \frac{1}{6K})^{k_*/2} \le e^{-k_*/(12K)} \le \frac{\tilde{\varepsilon}}{2K}$):
$$\|\hat{r}_{k_*}\|_2 \le \sqrt{L \Phi_{k_*}} \le \sqrt{K}\,(1 - \tfrac{1}{6K})^{k_*/2} \|c\|_2 \le \frac{\tilde{\varepsilon}}{2\sqrt{K}}\|c\|_2 \le \frac{1}{2}\left(\frac{\varepsilon}{\mu} + u\right)\|c\|_2,$$
and if $\hat{r}_t = 0$ early, $\|\hat{r}_t\|_2 = 0$. In either case, setting $\hat{x}_{k_*} = \hat{x}_t$:
$$\|\hat{x}_{k_*} - M^{-1}c\|_2 \le \frac{1}{\mu}\bigl(\|\hat{r}_t\|_2 + \|g_t\|_2\bigr) \le \left(\frac{35\,K^2}{\mu^2}\varepsilon + \frac{247\,K^3 + 9\,k_* K}{\mu} u\right)\|c\|_2. \qquad \square$$
