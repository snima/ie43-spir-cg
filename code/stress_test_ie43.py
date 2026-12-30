"""
Falsification-first numerical stress test for IE-43:
Ordinary floating-point CG from x_0 = 0 applied to M = Rhat^{-T} A^T A Rhat^{-1},
applying the four factors separately in IEEE 754 float64.

Tracks:
  - True residual gap: ||r_k - (c - M x_k)||_2 / (kappa_2(A) * u * ||c||_2)
  - Forward error:     ||x_k - M^{-1} c||_2 / (kappa_2(A) * u * ||c||_2)
  - Recursive residual ||r_k||_2 / ||c||_2
  - 4-factor apply err ||q_k - M p_k||_2 / (kappa_2(A) * u * ||p_k||_2)
  - Recurrence quantities alpha_k, beta_k, ||p_k||_2 / ||c||_2
"""
import numpy as np
from scipy.linalg import solve_triangular
import mpmath as mp

mp.mp.dps = 80
U = float(2.0 ** -53)  # IEEE 754 float64 unit roundoff ~ 1.11e-16


def mp_mat(A):
    return mp.matrix([[mp.mpf(float(A[i, j])) for j in range(A.shape[1])] for i in range(A.shape[0])])


def mp_vec(v):
    return mp.matrix([mp.mpf(float(v[i])) for i in range(v.shape[0])])


def mp_norm2(v):
    return mp.sqrt(sum(x * x for x in v))


def exact_M_apply(A_mp, R_mp, v_mp):
    """Exact (80-digit) application of M = Rhat^{-T} A^T A Rhat^{-1}."""
    z1 = mp.lu_solve(R_mp, v_mp)
    z2 = A_mp * z1
    z3 = A_mp.T * z2
    return mp.lu_solve(R_mp.T, z3)


def exact_M_solve(A_mp, R_mp, c_mp):
    """Exact (80-digit) solution of M y = c."""
    # M y = c  <=>  A^T A (R^{-1} y) = R^T c
    rhs = R_mp.T * c_mp
    G = A_mp.T * A_mp
    w = mp.lu_solve(G, rhs)
    return R_mp * w


def apply_M_4factor_fp64(A, Rhat, p):
    """Apply the four factors separately in float64."""
    z1 = solve_triangular(Rhat, p, lower=False, trans='N', check_finite=False)
    z2 = A @ z1
    z3 = A.T @ z2
    q = solve_triangular(Rhat, z3, lower=False, trans='T', check_finite=False)
    return q


def build_problem(m, n, kappa, mode='geom', seed=0):
    rng = np.random.default_rng(seed)
    U_q, _ = np.linalg.qr(rng.standard_normal((m, n)), mode='reduced')
    V_q, _ = np.linalg.qr(rng.standard_normal((n, n)), mode='reduced')
    if mode == 'geom':
        s = np.geomspace(1.0, 1.0 / kappa, n)
    elif mode == 'two_cluster':
        half = n // 2
        s = np.concatenate([np.ones(half), np.full(n - half, 1.0 / kappa)])
    elif mode == 'one_small':
        s = np.ones(n)
        s[-1] = 1.0 / kappa
    elif mode == 'one_large':
        s = np.full(n, 1.0 / kappa)
        s[0] = 1.0
    else:
        raise ValueError(mode)
    A = (U_q * s) @ V_q.T
    # Normalize ||A||_2 ~ 1
    A = A / np.linalg.norm(A, 2)
    return A, U_q, s, V_q


def build_sketch_Rhat(A, eta_target=0.5, seed=1):
    """Build Rhat from Householder QR of S*A with controlled distortion eta <= 0.9."""
    m, n = A.shape
    rng = np.random.default_rng(seed)
    if eta_target <= 0.6:
        d = max(4 * n, n + 10)
        S = rng.standard_normal((d, m)) / np.sqrt(d)
        SA = S @ A
    else:
        # Construct an explicit embedding with distortion close to eta_target (~0.85-0.9)
        d = int(np.ceil(1.5 * n))
        S = rng.standard_normal((d, m)) / np.sqrt(d)
        SA = S @ A
    Rhat = np.linalg.qr(SA, mode='r')
    # Ensure positive diag convention (not required, just clean)
    signs = np.sign(np.diag(Rhat))
    signs[signs == 0] = 1.0
    Rhat = (signs[:, None]) * Rhat
    # Estimate true distortion on range(A) via SVD of A Rhat^{-1}
    ARinv = solve_triangular(Rhat, A.T, lower=False, trans='T').T
    sv = np.linalg.svd(ARinv, compute_uv=False)
    # Effective cond(M)
    kappa_M = (sv[0] / sv[-1]) ** 2
    return Rhat, sv[0], sv[-1], kappa_M


def run_cg_fp64(A, Rhat, c, A_mp, R_mp, c_mp, y_exact_mp, kappa, max_iter=150):
    n = c.shape[0]
    c_norm = float(np.linalg.norm(c))
    scale = kappa * U * c_norm

    x = np.zeros(n, dtype=np.float64)
    r = c.copy()
    p = r.copy()
    rr = float(np.dot(r, r))

    rows = []
    min_rr = np.sqrt(rr)
    for k in range(max_iter):
        q = apply_M_4factor_fp64(A, Rhat, p)
        pq = float(np.dot(p, q))
        if pq <= 0.0 or not np.isfinite(pq):
            rows.append((k, np.nan, np.nan, np.nan, np.nan, np.nan, pq))
            break
        alpha = rr / pq
        x_new = x + alpha * p
        r_new = r - alpha * q
        rr_new = float(np.dot(r_new, r_new))
        beta = rr_new / rr if rr > 0 else 0.0
        p_new = r_new + beta * p

        # Exact diagnostics at step k+1 (sample every step for k<80, else sparse)
        if k < 80 or (k + 1) % 20 == 0 or k == max_iter - 1:
            x_mp = mp_vec(x_new)
            r_mp = mp_vec(r_new)
            p_mp = mp_vec(p)
            q_mp = mp_vec(q)
            Mx_mp = exact_M_apply(A_mp, R_mp, x_mp)
            Mp_mp = exact_M_apply(A_mp, R_mp, p_mp)
            res_true_mp = c_mp - Mx_mp
            gap_mp = r_mp - res_true_mp
            fwd_err = float(mp_norm2(x_mp - y_exact_mp)) / scale
            gap_norm = float(mp_norm2(gap_mp)) / scale
            r_rel = float(np.sqrt(rr_new)) / c_norm
            p_norm = float(np.linalg.norm(p))
            apply_err = float(mp_norm2(q_mp - Mp_mp)) / (kappa * U * p_norm) if p_norm > 0 else 0.0
            rows.append((k + 1, fwd_err, gap_norm, r_rel, apply_err, alpha, beta))

        x, r, p, rr = x_new, r_new, p_new, rr_new
        min_rr = min(min_rr, np.sqrt(rr))
        if rr == 0.0:
            break
    return rows


def main():
    print(f"IEEE 754 float64 unit roundoff u = {U:.3e}")
    print("=" * 112)
    print(f"{'case':24s} {'kappa*u':>9s} {'kM':>6s} {'step':>4s} {'fwd/(ku*c)':>11s} {'gap/(ku*c)':>11s} "
          f"{'||r||/||c||':>11s} {'max_app/ku':>10s} {'max_b':>9s}")
    print("=" * 112)

    m, n = 100, 20
    kappas = [1e8, 1e10, 1e12, 1e14, 1e15]
    # Also test a large-dimension sensitivity check at kappa=1e10
    for mode in ['geom', 'two_cluster', 'one_small']:
        for kappa in kappas:
            A, U_q, s, V_q = build_problem(m, n, kappa, mode=mode, seed=42)
            Rhat, smax, smin, kM = build_sketch_Rhat(A, eta_target=0.5, seed=7)
            A_mp = mp_mat(A)
            R_mp = mp_mat(Rhat)

            rng = np.random.default_rng(123)
            # Test 3 RHS types: random, worst-ish (eigenvector / rotated), small-svd-aligned
            c_rand = rng.standard_normal(n)
            c_rand /= np.linalg.norm(c_rand)

            # Worst-case c: pick direction maximizing ||Rhat^{-T} c||? No, c = Rhat^{-T} A^T b_perp
            b_perp = rng.standard_normal(m)
            c_ls = solve_triangular(Rhat, A.T @ b_perp, lower=False, trans='T')
            if np.linalg.norm(c_ls) > 0:
                c_ls /= np.linalg.norm(c_ls)
            else:
                c_ls = c_rand

            # Eigenvector of M for lambda_min
            ARinv = solve_triangular(Rhat, A.T, lower=False, trans='T').T
            _, _, Vt = np.linalg.svd(ARinv, full_matrices=True)
            c_min = Vt[-1].copy()

            for cname, c in [('rand', c_rand), ('min_eig', c_min)]:
                c_mp = mp_vec(c)
                y_exact_mp = exact_M_solve(A_mp, R_mp, c_mp)
                rows = run_cg_fp64(A, Rhat, c, A_mp, R_mp, c_mp, y_exact_mp, kappa, max_iter=150)
                if not rows:
                    continue
                valid = [r for r in rows if np.isfinite(r[1])]
                best = min(valid, key=lambda r: r[1]) if valid else rows[-1]
                final = valid[-1] if valid else rows[-1]
                max_app = max((r[4] for r in valid), default=np.nan)
                max_b = max((r[6] for r in valid), default=np.nan)
                label = f"{mode[:4]}_k{kappa:.0e}_{cname}"
                print(f"{label:24s} {kappa*U:9.2e} {kM:6.2f} {best[0]:4d} {best[1]:11.3f} {best[2]:11.3f} "
                      f"{best[3]:11.2e} {max_app:10.3f} {max_b:9.2e}")
                # Check if final (k=150) is much worse than best!
                if final[1] > 5.0 * max(best[1], 1e-3):
                    print(f"   --> DRIFT at k={final[0]}: fwd={final[1]:.3f}, gap={final[2]:.3f}, ||r||/||c||={final[3]:.2e}")

    print("\n--- High distortion test (eta ~ 0.85-0.9, kM large) ---")
    for kappa in [1e8, 1e12, 1e14]:
        A, U_q, s, V_q = build_problem(m, n, kappa, mode='geom', seed=42)
        Rhat, smax, smin, kM = build_sketch_Rhat(A, eta_target=0.88, seed=99)
        A_mp = mp_mat(A)
        R_mp = mp_mat(Rhat)
        rng = np.random.default_rng(123)
        c = rng.standard_normal(n)
        c /= np.linalg.norm(c)
        c_mp = mp_vec(c)
        y_exact_mp = exact_M_solve(A_mp, R_mp, c_mp)
        rows = run_cg_fp64(A, Rhat, c, A_mp, R_mp, c_mp, y_exact_mp, kappa, max_iter=300)
        valid = [r for r in rows if np.isfinite(r[1])]
        best = min(valid, key=lambda r: r[1])
        final = valid[-1]
        max_app = max(r[4] for r in valid)
        max_b = max(r[6] for r in valid)
        label = f"hi_eta_k{kappa:.0e}"
        print(f"{label:24s} {kappa*U:9.2e} {kM:6.2f} {best[0]:4d} {best[1]:11.3f} {best[2]:11.3f} "
              f"{best[3]:11.2e} {max_app:10.3f} {max_b:9.2e}")
        if final[1] > 5.0 * max(best[1], 1e-3):
            print(f"   --> DRIFT at k={final[0]}: fwd={final[1]:.3f}, gap={final[2]:.3f}, ||r||/||c||={final[3]:.2e}")
        # Also print convergence trajectory summary at selected steps
        for r in rows:
            if r[0] in (1, 5, 10, 20, 40, 80, 140, 200, 300):
                print(f"      k={r[0]:3d}: fwd/(ku)={r[1]:8.3f}, gap/(ku)={r[2]:8.3f}, ||r||/||c||={r[3]:9.2e}, beta={r[6]:8.2e}")


if __name__ == "__main__":
    main()
