# IE-43. Proof of the operation-level theorem

Nima Sahraneshinsamani, January 2027

This note is the readable proof of the two general theorems in `lean-ie43/Challenge.lean`: `Spir.cg_inner_solver_stable`, which starts from standard error bounds, and `Spir.cg_inner_solver`, which starts from individual rounded operations. Norms are Euclidean. The arithmetic model is the relative one of [Epperly, Meier and Nakatsukasa, Section 6](https://arxiv.org/html/2406.03468v3#S6). Overflow and underflow are not modelled.

## 1. Statement

Let $A\in\mathbb R^{m\times n}$ with $\|Ax\|\le s\|x\|$ and $s\|x\|\le\kappa\|Ax\|$, for example $s=\|A\|$ and $\kappa=\kappa_2(A)$. Let the sketch satisfy $0.1\|Ax\|\le\|SAx\|\le1.9\|Ax\|$. Put $\delta=\kappa u$. The constants $a,b,q\ge0$ and $g\ge1$ stand for the polynomial dimension factors of the kernels. Assume the following bounds.

1. The stored sketch $B$ satisfies $\|(B-SA)x\|\le b\,us\|x\|$.
2. QR is backward stable. Some $Q$ with $Q^TQ=I$ satisfies $\|(QR-B)x\|\le q\,us\|x\|$.
3. Each solve is backward stable. The computed $x$ satisfies $(T+E)x=p$ with $\|E\|\le a\,us$, for $T=R$ and $T=R^T$.
4. Each product satisfies $\|y-Ax\|\le a\,us\|x\|$ or $\|z-A^Ty\|\le a\,us\|y\|$.
5. In CG, a computed dot of $x$ and $y$ has error at most $g\,u\|x\|\|y\|$. A quotient has relative error at most $u$. An update $x+\alpha p$ has error at most $3u(\|x\|+|\alpha|\|p\|)$.
6. The stored right side satisfies $\|c'-c\|\le u\|c\|$.

Errors may depend on the step and on the vectors. Write $K=15774a+30000g$ and $M=R^{-T}A^TAR^{-1}$.

**Theorem 1.** If $[5\cdot10^7K+500(b+q)]\,\kappa u\le1$, then $R$ and $M$ are nonsingular. CG from zero with the four factors applied separately, stopped at the first zero residual or at a limit that depends only on $n,a,g,\kappa,u$, has nonzero denominators, takes at most $\lceil5040\log(21/u)\rceil$ steps, and returns $\widehat y$ with
$$
 \|\widehat y-M^{-1}c\|\le[8(251K+65000\cdot200000\,n)+2\cdot10^{23}(30n+1)^5K+4]\,\kappa u\|c\|.
$$

No lower bound on $n$ in terms of $\log(1/u)$ is used. Section 7 derives items 2 to 5 for an explicit algorithm with $d\le n^3$ sketch rows.

**Plan.** Sections 2 and 3 show that $M$ has spectrum in $[1/4,105]$ and that the four factors give a product with error $\varepsilon\|p\|$, $\varepsilon=15774a\delta$. Then put
$$
 \gamma=gu,\qquad \lambda=\varepsilon+30000\gamma\le K\delta\le2\cdot10^{-8},\qquad N=\lceil1400\log(21/\lambda)\rceil .
$$
Case 1 is $N\le200000n$. CG runs to step $N$ at most, and Section 4 gives the error $4(251\lambda+65000Nu)\|c'\|$. Case 2 is $N>200000n$. CG runs to step $\min\{30n,\lceil5040\log(21/u)\rceil\}$ at most, and Section 5 gives the error $10^{23}(30n+1)^5(\varepsilon+\gamma)\|c'\|$. Section 6 combines them.

## 2. Geometry of the computed factor

The precision condition gives $(b+q)\delta\le1/500$. Since $\|QRx\|=\|Rx\|$, items 1 and 2 give
$$
 |\|Rx\|-\|SAx\||\le(b+q)us\|x\|\le(b+q)\kappa u\|Ax\|\le0.002\|Ax\| .
$$
Hence $0.098\|Ax\|\le\|Rx\|\le1.902\|Ax\|$. So $R$ is nonsingular and, with $Z=AR^{-1}$,
$$
 \|Z\|\le11,\qquad \|R^{-1}\|\le11\kappa/s,\qquad I/4\preceq M=Z^TZ\preceq105I .
$$

## 3. The four factors

Let $x,y,z,w$ be the four computed vectors for the input $p$. Item 3 gives $\|Rx-p\|\le a\,us\|x\|$ and $\|R^Tw-z\|\le a\,us\|w\|$. The precision condition gives $15774a\delta\le1$.

From $s\|x\|\le11\kappa\|Rx\|$ and $11a\delta\le1/2$ we get $s\|x\|\le22\kappa\|p\|$. Since $Zp-Ax=Z(p-Rx)$,
$$
 \|y-Zp\|\le(11+1)a\,us\|x\|\le264a\delta\|p\|,\qquad \|y\|\le12\|p\| .
$$
Multiplying by $R^{-T}$ gives $\|w-Z^Ty\|\le11\kappa(a\,u\|w\|+a\,u\|y\|)=11a\delta(\|w\|+\|y\|)$, and so $\|w\|\le300\|p\|$. Therefore
$$
 \|w-Mp\|\le11\|y-Zp\|+\|w-Z^Ty\|\le(2904+3300+132)a\delta\|p\|\le15774a\delta\|p\| .
$$
The Lean proof uses the larger constant because it shares a lemma with the operation-level version.

## 4. Case 1: a linear error budget

Here $c$ denotes the stored right side. Write $q=Mp+dq$ for the computed product, $\|dq\|\le\varepsilon\|p\|$, and
$$
 x_+=x+\alpha p+dx,\qquad r_+=r-\alpha q+dr,\qquad p_+=r_++\beta p+dp .
$$

### 4.1 Time budget

$N\lambda\le1/1000$. Indeed $21\cdot5\cdot10^7<\exp(30)$ since $e>2$, and
$\log(21/\lambda)\le30+1/(5\cdot10^7\lambda)$ by $\log x\le x-1$. The ceiling adds at most one. Since $\lambda\ge u$, $N\le\lceil5040\log(21/u)\rceil$. If $\lambda>1/(10^{24}(30n+1)^2)$ then
$\log(21/\lambda)\le 5+24\cdot4+2(5+n)$ by $30n+1\le31n$, $e>2$. Hence $N\le200000n$. Otherwise $(30n+1)^2(\varepsilon+\gamma)\le10^{-24}$, which is the hypothesis of Section 5. So for every precision one of the two sections applies.

### 4.2 Local normalization and denominators

In Sections 4.2 to 4.4 the letters $a,d,g,h,e,t$ are local and refer to one step.

Let $s=\|r\|>0$, $v=r/s$, $z=p/s$, $w=Mz$, $h=dq/s$, $Q_0=q/s=w+h$, $a=\alpha$, $d=dr/s$, $R_0=r_+/s=v-a Q_0+d$, and $t=\|R_0\|$. Uppercase $Z,W,Q_1$ denote the norms of $z,w,Q_0$. Maintain
$$
 \xi=v^Tz-1,\qquad J=(z-v)^Tw,\qquad
 |\xi|\le i\lambda,\quad |J|\le8000i\lambda. \tag{4.1}
$$
Both are initially zero, and throughout $|\xi|\le.001$, $|J|\le8$. In particular $Z\ge.9$. With $B=z^Tw$ we have $B\le W+8$, $Z^2\le4B$, $W^2\le105 B$ by diagonalizing $M$. Thus $W\le125$, $B\le133$, $Z\le25$. Now $\|h\|\le\varepsilon Z$, $Q_1\le106Z$, $P_0=z^TQ_0\ge.249 Z^2>0$. The curvature error divided by $p^Tq$ has modulus at most $500\gamma$ and both squared-norm dots needed as denominators are positive before use. The relative multiplier $A=aP_0-1$ obeys $|A|\le600\gamma$, since its numerator after subtraction is bounded by $2\gamma+\gamma^2+500\gamma$ and denominator below by $1-500\gamma$. Similarly, if $t>0$, $\beta=t^2 g$ with $|g-1|\le4\gamma$. These estimates use $\gamma\le10^{-12}$.

From $P_0\le134$ and the lower bound above obtain
$$
 1/150\le a\le6,\quad aZ^2\le4.1,\quad aZ\le5.
$$
Also $aW^2\le105(1+600\gamma+4.1\varepsilon)\le106$. As $Q_1\le W+25\varepsilon$, $Q_1\le126$ and $aQ_1^2\le110$. Hence $aQ_1\le26$ and $aZ Q_1\le22$ by squaring. Thus
$\|d\|\le81u$, $t\le28$, $tZ\le(1+81u)Z+aZ Q_1\le48$. The latter joint estimate avoids multiplying two independent worst cases.

### 4.3 The cancellation

When $t>0$, set $v'=r_+/s_+$, $z'=p_+/s_+$, $e=dp/s_+$, $w'=Mz'$. Then $t v'=R_0$, $z'=v'+tgz+e$, $\|e\|\le3u(1+1.01\cdot48)\le150u$. Crudely $\|z'\|\le50$, $\|w'\|\le5250$.
Since $R_0^Tz=\xi-A+d^Tz$, it follows that
$\xi'=g(\xi-A+d^Tz)+v'^Te$. Its increment is at most $(4\cdot.001+1.01(600+81\cdot25)+150)\gamma\le\lambda$.

The crucial identity is
$$
 t z'^T w = J+
 \frac{(g(1+A)-1)t^2-A+d^Tv+R_0^Td}{a}
 +(z-v)^Th-R_0^Th-gt^2z^Th+t e^Tw. \tag{4.2}
$$
Indeed $R_0^Tv=1-a v^T Q_0+d^Tv=-A+aJ+a(z-v)^Th+d^Tv$. Use $aR_0^TQ_0=R_0^Tv-t^2+R_0^Td$ and expand $t z'^T w$. This cancels the entire accumulated $\xi$ before taking absolute values. In particular there is no division by $t$ in the bound. The coefficient of $\gamma$ in (4.2) beyond $J$ is at most
$$
 150(610\cdot28^2+600+81+28\cdot81)+28\cdot150\cdot125 < 74\cdot10^6 .
$$
The coefficient of $\varepsilon$ is at most $26\cdot25+28\cdot25+1.01\cdot48^2<3700$. Thus $|t z'^Tw-J|\le4000\lambda$. By symmetry $J'=g t z'^T w+e^T w'$. Its increment is at most
$1.01\cdot4000\lambda+(4\cdot8+150\cdot5250)\gamma\le8000\lambda$.
This closes (4.1). The proof does not take a step from a zero residual.

### 4.4 Descent and forward error

Write $\Phi(r)=r^TM^{-1}r$, $B_i=\sqrt{\Phi(r_i)}$ and $f=d-ah$. Polarization gives
$$
 \Phi(R_0)-\Phi(v)=-a(R_0^Tz+v^T z)+(R_0+v)^TM^{-1}f.
$$
Here $|R_0^Tz|\le.01$, $v^Tz\ge.99$ and $\|f\|\le6\lambda$. The last term has modulus at most $29\cdot4\cdot6\lambda<.08/150$. This proves
$\Phi(r_+)\le\Phi(r)-.9a s^2\le(1-1/700)\Phi(r)$, including $t=0$.
Moreover $B_i+B_{i+1}\le4s$, so $a s\le5(B_i-B_{i+1})$. Consequently the sum of $a\|p\|$ over any prefix is at most $125 B_0\le250\|c\|$.

For $G=r-(c-Mx)$ maintain
$$
 \|G_i\|+125\varepsilon B_i\le(250\varepsilon+65000i u)\|c\|.
$$
This holds initially, and its right side is at most $\|c\|$ by $N\lambda\le.001$ and $30000u\le\lambda$. Thus $s\le21\|c\|$, $\|x\|\le4(1+1+21)\|c\|$, $a\|p\|\le105\|c\|$, $\|dx\|\le591u\|c\|$. Use $G_+=G-a\,dq+Mdx+dr$ and $105\cdot591+81\cdot21\le65000$ together with the telescoping bound to close the induction. At the stop the stored residual norm is at most $\lambda\|c\|$, since $420(1-1/700)^N\le420(\lambda/21)^2$. Apply $\|M^{-1}\|\le4$ to prove the bound of Case 1.

## 5. Case 2: a cutoff of 30n steps

Put $D=30n$, $H=D+1$, $B=225$ and $\tau=\varepsilon+\gamma$. By Section 4.1, $H^2\tau\le10^{-24}$. CG stops at the first zero residual or at $k=\min\{D,\lceil5040\log(21/u)\rceil\}$. Write $s_i=\|r_i\|$ and $a_i=\alpha_i$. In this section $a$ without an index is the current $\alpha$, not the kernel constant. If $c=0$ there is nothing to prove.

### 5.1 Local bounds

Use $\Phi_i=r_i^TM^{-1}r_i$, $\xi_i=r_i^Tp_i/s_i^2-1$ and
$\psi_i=p_i^TMp_{i-1}/s_{i-1}^2$ with $\psi_0=0$.
At every active step we maintain

$$
 |\xi_i|\le10^7 i\tau,\qquad |\psi_i|\le10^{13} i^2\tau,\qquad
 p_i^TMp_i\le210s_i^2. \tag{2}
$$

These hold at initialization. They imply $|\xi_i|<1/8$, $|\psi_i|<1$ and $7s_i/8\le\|p_i\|\le30s_i$, by Cauchy–Schwarz and the lower spectral bound.

**Divisions and updates.** We have $\|q\|\le3180s_i$ and
$(1/4-\varepsilon)\|p\|^2\le p^Tq\le(210+900\varepsilon)s_i^2$.
The relative dot error in $\sigma$ is at most $500\gamma$ since $(105+\varepsilon)/(1/4-\varepsilon)<500$. Both dots are positive. Writing

$$
 a\,p^Tq=(1+A_i)s_i^2,\qquad
 \beta=(1+b_i)t_i^2,\qquad t_i=s_{i+1}/s_i,
$$

gives $|A_i|\le1000\gamma$, $|b_i|\le4\gamma$. Indeed the numerator of each relative multiplier is a product of two factors $1+\theta$, $|\theta|\le\gamma$, and its denominator is $1+\theta'$ with $|\theta'|\le500\gamma$ or $\gamma$, respectively. Only the first multiplier is used if $s_{i+1}=0$. Consequently

$$
 1/315\le a\le8,\quad \|dr\|\le80000u s_i,\quad
 f_i=dr_i-a_i dq_i,\qquad\|f_i\|\le81000\tau s_i. \tag{3}
$$

**Descent.** Put $v=r-aMp$ so $\|v\|\le26000s_i$. Direct expansion gives

$$
 \Phi_{i+1}-\Phi_i=
 -a(1+2\xi_i-A_i)s_i^2-a^2p^Tdq+2v^TM^{-1}f_i+f_i^TM^{-1}f_i .
$$

The first coefficient in parentheses is at least $0.74$. The last three terms divided by $s_i^2$ have total absolute value at most
$64\cdot900\tau+8\cdot26000\cdot81000\tau+4(81000\tau)^2<0.24/315$.
Thus

$$
 \Phi_{i+1}\le\Phi_i-a_i s_i^2/2\le(1-1/2520)\Phi_i.
 \tag{4}
$$

In particular $s_j\le21s_i$ for any later reached $j$, using $s_j^2\le105\Phi_j$ and $\Phi_i\le4s_i^2$. Thus $t_i\le21$. If another direction is formed, $\|dp_i\|\le3u(1+2\cdot21\cdot30)s_{i+1}\le4000u s_{i+1}$ and crudely $\|p_{i+1}\|\le27000s_i$.

**Local scalar defects.** Set $w_i=r_{i+1}^Tp_i/s_i^2$. The same product is used in the denominator and residual, whence

$$
 w_i=\xi_i-A_i+dr_i^Tp_i/s_i^2,\qquad
 \xi_{i+1}=(1+b_i)w_i+r_{i+1}^Tdp_i/s_{i+1}^2 .
$$

Hence $|w_i-\xi_i|\le 3\cdot10^6\tau$ and $|w_i|\le2\cdot10^7 H\tau$. Since $4\tau |w_i|+4000\tau+3\cdot10^6\tau\le10^7\tau$, the next $\xi$ bound follows whenever needed.

Define $C_i=r_{i+1}^Tr_i/s_i^2$. For $i>0$ put $g=1+b_{i-1}$, and for $i=0$ omit all terms with preceding indices, taking $g=1$. Substituting $r_i=p_i-\beta_{i-1}p_{i-1}-dp_{i-1}$ and $r_{i+1}=r_i-a_iMp_i+f_i$ gives

$$
 C_i=g a_i\psi_i+J_i,\quad
 J_i=w_i-g w_{i-1}-g f_i^Tp_{i-1}/s_{i-1}^2-r_{i+1}^Tdp_{i-1}/s_i^2 .
 \tag{5}
$$

Here $J_0=w_0$. Using $|w_j|\le 2\cdot10^7(i+1)\tau$ for $j\le i$, the last two terms cost at most $(2\cdot81000\cdot21\cdot30+21\cdot4000)\tau$. Therefore $|J_i|\le2\cdot10^8(i+1)\tau$ and
$|C_i|\le2\cdot10^{14}H^2\tau$. This weighted local orthogonality also holds at the last update. It needs no lower bound on $t_i$.

For a continuing step, expand $p_{i+1}^Tq_i$ first by the direction update and then use $a_iq_i=r_i-r_{i+1}+dr_i$. This gives

$$
 a_i\psi_{i+1}=C_i+[(1+b_i)(1+A_i)-1]t_i^2
 +\frac{r_{i+1}^Tdr_i+a_i dp_i^Tq_i-a_i p_{i+1}^Tdq_i}{s_i^2}.
 \tag{6}
$$

The absolute cost beyond $C_i$ is at most
$(2000\cdot21^2+21\cdot80000+8\cdot4000\cdot21\cdot3180+8\cdot27000\cdot30)\tau$.
Together with $J_i$ this is below $10^{10}(i+1)\tau$. By (5)–(6),

$$
 |\psi_{i+1}|\le (1+4\tau)10^{13}i^2\tau+315\cdot10^{10}(i+1)\tau
 \le10^{13}(i+1)^2\tau,
$$

since $4\tau i^2\le4\cdot10^{-24}$. Finally $X=\|p_{i+1}\|_M/s_{i+1}$ satisfies
$X^2\le (1+4000u)\sqrt{105}\,X+(1+4\gamma)|\psi_{i+1}|\le12X+2$
by the direction update and Cauchy–Schwarz in the $M$-inner product. This yields $X<14$ and closes (2). The induction establishes (3)–(5) through the last active step even when no further direction is formed.

### 5.2 A singular tridiagonal matrix and a one-sided commutator

Only the case $k=D$ and $s_0,\ldots,s_D>0$ needs this construction. All indices start at zero. Put $v_i=r_i/s_i$, $V=[v_0,\ldots,v_D]$, and let $e_i$ denote coordinate vectors in dimension $H$. Define

$$
 T=\sum_{i=0}^{D-1}a_i^{-1}(e_i-t_i e_{i+1})(e_i-t_i e_{i+1})^T .
$$

This last diagonal entry is chosen for the proof. No division at step $D$ is used. It is positive semidefinite by construction. The vector $h_i=s_0/s_i$ satisfies $Th=0$ exactly.

Write $E=MV-VT$. For $i<D$, using $Mp_i=(r_i-r_{i+1}+f_i)/a_i$ twice gives

$$
 E e_i=\frac{f_i}{a_i s_i}
 -\frac{\beta_{i-1} f_{i-1}}{a_{i-1}s_i}
 -\frac{b_{i-1}t_{i-1}}{a_{i-1}}(v_{i-1}-t_{i-1}v_i)
 -\frac{M dp_{i-1}}{s_i}. \tag{7}
$$

At zero only the first term occurs. By (3), the column norm is bounded by
$[315(81000+42\cdot81000+4\cdot21\cdot22)+105\cdot4000]\tau\le2\cdot10^9\tau$.
The column $E e_D$ can be large.

Write $G=V^TV=I+U+U^T$, with $U$ strictly upper triangular, and $F=TU-UT$. The tridiagonal bandwidth implies $F$ is upper triangular including its diagonal. Thus $F-F^T=TG-GT=V^TE-E^TV$. For $i<j<D$ this gives $|F_{ij}|\le4\cdot10^9\tau$. On the diagonal,

$$
 F_{ii}=-C_{i-1}/a_{i-1}+C_i/a_i \qquad(0\le i<D)
$$

with the preceding term absent at zero. Indeed $t_i v_i^Tv_{i+1}=C_i$. By (5), $|F_{ii}|\le2\cdot10^{17} H^2\tau$. Let $\Pi=I-e_De_D^T$. Frobenius bounds now give

$$
 \|E\Pi\|,\ \|F\Pi\|\le 2\cdot10^{17} H^3\tau=:J . \tag{8}
$$

In particular the large last column has not entered either estimate. No assumption on global orthogonality has been made.

### 5.3 The spectrum of T

The estimates in (8) hold in Frobenius norm, by counting entries.

For $i<D$, take the inner product of $MV=VT+E$ in column $i$ with $v_i$. As $t_jv_j^Tv_{j+1}=C_j$, we get

$$
 T_{ii}=v_i^TMv_i+C_{i-1}/a_{i-1}+C_i/a_i-v_i^TE e_i,
$$

omitting the previous term for $i=0$. Thus $T_{ii}\le105+2\cdot315\cdot2\cdot10^{14}H^2\tau+2\cdot10^9\tau<106$.

At the last diagonal put $i=D-1$, $P_i=I-v_i v_i^T$. Apply $P_i$ to $r_{i+1}=r_i-a_iMp_i+f_i$, keeping the component $v_i^Tr_{i+1}/s_i=C_i$ separately. Since $M^2\preceq105 M$,

$$
 \frac{t_i}{\sqrt{a_i}}
 \le \frac{|C_i|+\|f_i\|/s_i}{\sqrt{a_i}}
     + \sqrt{\frac{105a_i p_i^TMp_i}{s_i^2}}
 \le 18(2\cdot10^{14}H^2\tau+81000\tau)
     +\sqrt{105(1+1000\tau+8\cdot900\tau)} < 10.5 .
$$

Indeed $a_i p_i^TMp_i=(1+A_i)s_i^2-a_i p_i^Tdq_i$. Hence $T_{DD}=t_i^2/a_i<111$. The sum-of-squares formula for $T$ gives
$y^TTy\le 2\sum_i T_{ii}y_i^2$ by $(a-b)^2\le2(a^2+b^2)$. Therefore $0\preceq T\preceq222I\preceq BI$.

### 5.4 A bounded polynomial with prescribed zeros

Set $q=30$. For $x\in[0,B]$ write $1-2x/B=\cos\theta$ with $0\le\theta\le\pi$. Use the normalized Fejér kernel

$$
 F_q(x)=q^{-2}\left|\sum_{j=0}^{q-1}e^{ij\theta}\right|^2
 =q^{-2}\left[q+2\sum_{j=1}^{q-1}(q-j)T_j(1-2x/B)\right],
$$

where $T_j$ is the Chebyshev polynomial of the first kind, distinct from the matrix $T$. This polynomial has degree $q-1$ and equals one at zero. The triangle inequality and the geometric sum give
$0\le F_q(x)\le\min(1,B/(q^2 x))$ for $x>0$, since $\sin^2(\theta/2)=x/B$. Here $B/q^2=1/4$. For each eigenvalue $\lambda$ of $M$ put
$P_\lambda(x)=(1-x/\lambda)F_q(x)$. When $x\le\lambda$ both factors lie in $[0,1]$. When $x>\lambda$, the modulus is at most $(x/\lambda)/(4x)\le1$.

The inequality $|\sin(j\theta)|\le j|\sin\theta|$ follows by induction from the addition formula, so $|T_j'|\le j^2$ on $[-1,1]$ including endpoints by continuity. The coefficients in the kernel expansion are nonnegative and sum to one. Thus $|F_q'|\le 2q^2/B=8$ and $|P_\lambda'|\le4+(1+4B)8<7300$. The product $P$ of these $n$ blocks (with multiplicities) has

$$
 \deg P=D,\quad P(0)=1,\quad P(M)=0,\quad
 \max_{[0,B]}|P|\le1,\qquad \max_{[0,B]}|P'|\le7300n . \tag{9}
$$

### 5.5 Transfer with the last column removed

For symmetric $Y,T$ with spectra in $[0,B]$, any compatible $X$ and any rectangular $Z$, define for $P(x)=\sum_{k=0}^D b_kx^k$

$$
 \mathcal L(Z)=\sum_{k=1}^D b_k\sum_{a=0}^{k-1}Y^{k-1-a}ZT^a .
$$

Telescoping gives $\mathcal L(YX-XT)=P(Y)X-XP(T)$. In left and right orthonormal eigenbases the $(i,j)$ entry of $\mathcal L(Z)$ is the corresponding entry of the transformed $Z$ times
$(P(\lambda_i(Y))-P(\lambda_j(T)))/(\lambda_i(Y)-\lambda_j(T))$, with the derivative for equal eigenvalues. The mean value theorem and orthogonal invariance of the Frobenius norm give $\|\mathcal L(Z)\|_F\le7300n\|Z\|_F$.

Crucially $\mathcal L(Z)e_0=\mathcal L(Z\Pi)e_0$ where $\Pi=I-e_De_D^T$. Indeed $T^a e_0$ has zero last coordinate for every $a\le D-1$ by tridiagonality. The projection is legitimate **before** the Frobenius estimate, only for this starting vector.

Use $Z=YX-XT$ for $(X,Y)=(V,M)$ and $(U,T)$. Since $P(M)=0$ and $Ue_0=0$, equations (8) and (9) give, with $z=P(T)e_0$,

$$
 \|Vz\|,\ \|Uz\|\le W:=7300n\cdot2\cdot10^{17} H^3\tau .
$$

From $V^TV=I+U+U^T$ we get $\|z\|^2=\|Vz\|^2-2z^TUz\le W^2+2W\|z\|$, so $\|z\|\le3W$. The exact kernel vector $h_i=s_0/s_i$ satisfies $h^Tz=1$. From (4), $\|h\|\le21\sqrt H\,s_0/s_D$, and hence

$$
 s_D\le63\sqrt H\, W s_0\le 4\cdot10^{21}H^5\tau s_0
$$

using $30n\le H$ and $\sqrt H\le H$.

### 5.6 The iterate at the stop

If the logarithmic horizon is reached, (4) gives $s_k\le21e^{-k/5040}s_0\le u s_0$. A zero residual satisfies the same upper bound. In the remaining case use the bound on $s_D$ above. For every executed step, $a_i\|p_i\|\le5040s_0$. The ordinary update gives $\|x_{i+1}\|\le(1+3u)(\|x_i\|+5040 s_0)$. Since $(1+3u)^H\le e^{3Hu}<2$, this yields $\|x_i\|\le11000H s_0$ and $\|dx_i\|\le50000Hu s_0$. The exact gap $g_i=r_i-c+Mx_i$ obeys

$$
 g_0=0,\qquad g_{i+1}=g_i+f_i+Mdx_i .
$$

Thus $\|g_t\|\le H(21\cdot81000\tau+105\cdot50000Hu)s_0\le10^7 H^2\tau s_0$. Multiplying $\|g_t\|+s_t$ by $\|M^{-1}\|\le4$ proves the bound of Case 2, since $4(10^7H^2+4\cdot10^{21}H^5)\le10^{23}H^5$ and $u\le\tau$. The bound on iterate rounding uses only $t\le D$. In particular no exact finite termination assertion, stagnation heuristic, or assumption $n\ge\log(1/u)$ occurs.

## 6. Proof of Theorem 1

CG is applied to the stored $c'$, with $\|c'\|\le2\|c\|$. Since $\|M^{-1}\|\le4$, replacing $c'$ by $c$ in the exact solution costs at most $4u\|c\|$. In Case 1, $\lambda\le K\delta$ and $N\le200000n$ give
$$
 2\cdot4(251\lambda+65000Nu)+4u\le[8(251K+65000\cdot200000\,n)+4]\delta .
$$
In Case 2, $\varepsilon+\gamma\le K\delta$ gives $2\cdot10^{23}(30n+1)^5K\delta+4u$. The sum of the two coefficients covers both cases. Both step limits are at most $\lceil5040\log(21/u)\rceil$. $\square$

## 7. From individual operations to the bounds

Now every addition, multiplication, division and square root has a relative error of at most $u$, and $n\le d\le n^3$. Dots are accumulated from left to right. Separate multiplication and addition is the general case. A fused multiply-add is the special case in which the product error is zero. With
$$
 D_0=31284n^2+264mn+60000n,\qquad P=5\cdot10^7D_0+2m+500(b+600n^5),
$$
the condition is $P\kappa u\le1$, and the conclusion is that of Theorem 1 with $K$ replaced by $D_0$.

### 7.1 Dots, products and updates

For $ku\le1/2$, induction on the length shows that a rounded dot of length $k$ has error at most $2ku\sum_i|x_iy_i|\le2ku\|x\|\|y\|$. So $g=2n$ in CG. Since $\|A\|_F\le\sqrt n\,s\le ns$, the products with $A$ and $A^T$ have errors at most $2n^2us\|x\|$ and $2mnus\|y\|$. In an update each entry has the factors $(1+e)(1+f)$, which gives the constant $3$.

### 7.2 One Householder step

In Sections 7.2 and 7.3, $g$ denotes $2du$, and $N$ denotes $\|v\|$.

Use padded columns in $\mathbb R^d$. At column $j$ freeze the prefix above $j$. Denote that prefix by $f$ and the active part by $x$, both extended by zeros. An already reduced column may be skipped. Otherwise $x\ne0$. Let
$$
 y=-\operatorname{sign}_+(x_j)\operatorname{fl}(\sqrt{\operatorname{fl}(x^Tx)}) e_j,\quad
 v=\operatorname{fl}(x-y),\quad X=f+x,\quad Y=f+y,
$$
where the sign at zero is positive. Store $Y$. For every later column $T$ compute $r=\operatorname{fl}(v^Tv)$, $z=\operatorname{fl}(v^TT)$, $a=\operatorname{fl}(2z/r)$, then multiply and subtract in $T-av$. Frozen coordinates may be copied exactly. Use the same $v$ for each column. The rounded dot model permits padding a shorter dot by zeros with zero rounding errors on the padded steps, including the first active addition. Earlier columns are unchanged and orthogonal to $v$ since they are zero on its support. The output is $R$ padded by zero rows.

For clarity the formal relation allows a larger collection of steps. A pivot split uses $f\perp x$, $f\perp v$, $x^Ty\le0$, the prescribed rounded length of $y$, and componentwise subtraction errors. These exact structural facts hold by the masks and the sign above. Each other column may be fixed if orthogonal to $v$, or updated by the displayed operations. Skips are allowed. The final zero padding and upper triangle are the output layout. None of these structural choices imposes a numerical accuracy test. Rank loss or a zero active subcolumn permits a skip. The proof of nonsingularity below excludes a singular output. For the standard loop, the earlier zeros are preserved by the masks, so induction gives the required final layout.

Write $g=2du\le.01$. For a rounded dot the absolute error is bounded by $g$ times the two norms by the dot bound in Section 7.1. Let $H_v T=T-2(v^TT)v/\|v\|^2$. Expanding the square proves norm preservation for $v\ne0$. For a pivot write $s_x=\|x\|$, $w=x-y$, $e=v-w$. Since $|\delta|\le u\le g$, the dot and square root imply
$$
 |\|y\|^2-s_x^2|\le6g s_x^2,\quad \|y\|\le2s_x .
$$
Indeed $|(1+\delta)^2-1|\le3g$, the rounded squared norm is nonnegative and at most $2s_x^2$, and the sharper bound $(1+g)s_x^2$ gives $1+3(1+g)\le6$. Also $s_x\le\|w\|\le3s_x$ by the sign, $\|e\|\le3g s_x$ and $N=\|v\|\ge s_x/2>0$. Hence $r\ge N^2/2>0$. For the pivot use the exact identity
$$
 2v^TX-N^2=s_x^2-\|y\|^2+2e^Ty-\|e\|^2.
$$
The absolute value is bounded by $(6+12+9g)g s_x^2\le21g s_x^2$. Thus $\|H_v X-(X-v)\|\le42g s_x$, and $\|(X-v)-Y\|=\|e\|$. In total $\|Y-H_v X\|\le45g\|X\|$.

For a trailing column $T$ write $t=\|T\|$, $h=v^TT$. Then $|z|\le2Nt$, $|a|r\le5Nt$, so $|a|N\le10t$. The scaled scalar defect satisfies
$$
 |aN^2-2h|\le |a|gN^2+2|z-h|+2|z|u\le16gNt.
$$
After cancelling $N>0$, the error of using $a$ instead of $2h/N^2$ is at most $16gt$. Rounded axpy contributes at most $3u(t+|a|N)\le33gt$. Every output column thus differs from its image under the same exact reflection by at most $50g$ times its original norm. A skipped step uses the identity.

### 7.3 Propagation to the geometry

If the current matrix $C$ has operator norm at most $L$, its column norms are at most $L$ by testing coordinate vectors. For the next matrix $C'$ the defect matrix $E=C'-H_v C$ has columns of norm at most $50gL$. For any $z$, $\|E^Tz\|^2\le n(50gL)^2\|z\|^2$. The adjoint estimate and $\sqrt n\le n$ yield
$$
 |\|C'z\|-\|Cz\||\le hL\|z\|,\qquad h=100ndu.
$$
The common reflection commutes with the column combination by linearity. With $L$ now an upper bound on the initial norm, after $k\le n$ steps the accumulated change is at most $2khL\|z\|$. Induct from zero since $2nh\le1$ keeps each current norm at most $2L$. Zero padding preserves the output norm. Therefore
$$
 |\|Rz\|-\|Bz\||\le200n^2du L\|z\|.
$$
The precision condition gives $mu\le1/2$, $D\kappa u\le1/50000000$, and $(b+600n^2d)\kappa u\le1/500$. These imply $g\le.01$, $2nh\le1$, and $bu\le1$. Take $L=3s$ using the sketch bound. The total change relative to $\|SAz\|$ is at most $(b+600n^2d)us\|z\|\le.002\|Az\|$. This yields the enclosure $[.098,1.902]$ relative to $\|Az\|$. By the argument of Section 2, $R$ is invertible and $M$ has spectrum in $[1/4,105]$. Upper triangularity then gives nonzero diagonal entries for both substitution orders.

### 7.4 Substitution

Within a row with coefficients $a_j$, solution $x$ and pivot $i$, initialize $t=p_i$. For already solved entries update $t\gets(t-a_jx_j(1+\delta))(1+\eta)$, with distinct errors bounded by $u$. Zero structural entries can be inserted as exact no-ops. Finish with $x_i=(t/a_i)(1+\theta)$. The formal relation unwinds these operations on a finite set and even permits any visit order. We show for $k$ terms including the pivot that
$$
 t_{\rm in}=\sum_j a_j(1+\xi_j)x_j,\qquad |\xi_j|\le2ku .
$$
For $k=1$ take $\xi_i=-\theta/(1+\theta)$. In the induction, undo the first update. The new coefficient has error $\delta$. Each remaining error becomes $(\xi_j-\eta)/(1+\eta)$. Its absolute value is at most $(2(k-1)u+u)/(1-u)\le2ku$ since $ku\le nu\le1/2$. This gives the two componentwise substitution contracts even when entries of $x$ vanish. The proof uses no division by a solution coordinate.

Since $\|R\|\le2s$ and $\|R\|_F\le2ns$, both solves have normwise error $4n^2us$. Section 3 with separate constants for the solves and for the two products gives $\varepsilon=(31284n^2+264mn)\delta$. Sections 4 to 6 then apply with $\gamma=2nu$.

## 8. The binary64 example

Take $A=I_{64}$, $S=\operatorname{diag}(1/8,15/8,1,\dots,1)$ and $u=2^{-53}$. Without rounding, $M=\operatorname{diag}(64,64/225,1,\dots,1)$ has condition number $225$. Here $\kappa=1$ and $P\kappa u<0.78$ for $b\le10^6$, so Section 7 applies. Moreover $\lambda=64971/2^{42}<1.5\cdot10^{-8}$ and $N\le44000<200000\cdot64$, so Case 1 gives the error
$$
 [8(251\lambda+65000Nu)+4u]\|c\|\le\|c\|/30000 .
$$

## 9. What is not claimed

The constants are very large and the result is theoretical. Stable application of the sketch is a hypothesis. The bound holds at the stated stop, not at every later step. The step limit depends on $\kappa$. The result concerns the inner solver, not the final least-squares solution.
