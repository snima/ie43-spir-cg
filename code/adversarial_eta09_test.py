"""
Round 2 adversarial eta = 0.9 stress test at larger dimensions (m = 400, n = 80).
Tests 6 structured worst-case RHS directions plus 50 random RHS vectors across
geom and two_cluster spectra and kappa_2(A)*u in [1e-8, 1e-3].
"""
import numpy as np
from scipy.linalg import solve_triangular
from stress_test_ie43 import build_problem, apply_M_4factor_fp64, U
from test_high_eta_lyapunov import make_distorted_Rhat


def run_one(A, Rhat, M_ref, Minv_ref, c, eps, kM, max_iter=300):
    n = c.shape[0]
    c = c / np.linalg.norm(c)
    y_ref = np.linalg.solve(M_ref, c)

    x = np.zeros(n)
    r = c.copy()
    p = r.copy()
    rr = float(r @ r)
    Phi = float(r @ (Minv_ref @ r))

    max_xi = max_psi_ku = max_s_sK = max_Phi_r = 0.0
    k_end = 0
    for k in range(1, max_iter + 1):
        q = apply_M_4factor_fp64(A, Rhat, p)
        pq = float(p @ q)
        if pq <= 0.0 or not np.isfinite(pq):
            return (np.nan, np.nan, np.nan, np.nan, np.nan, np.nan, k)
        alpha = rr / pq
        x_new = x + alpha * p
        r_new = r - alpha * q
        rr_new = float(r_new @ r_new)
        if rr_new == 0.0:
            x, r, rr = x_new, r_new, rr_new
            k_end = k
            break
        beta = rr_new / rr
        p_new = r_new + beta * p

        Phi_new = float(r_new @ (Minv_ref @ r_new))
        xi = abs(float(r_new @ p_new) - rr_new) / rr_new
        psi = abs(float(p_new @ (M_ref @ p))) / rr
        s_val = np.linalg.norm(p_new) / np.sqrt(rr_new)
        max_xi = max(max_xi, xi)
        max_psi_ku = max(max_psi_ku, psi / eps)
        max_s_sK = max(max_s_sK, s_val / np.sqrt(kM))
        if Phi > 1e-26:
            max_Phi_r = max(max_Phi_r, Phi_new / Phi)

        x, r, p, rr, Phi = x_new, r_new, p_new, rr_new, Phi_new
        k_end = k
        if np.sqrt(rr_new) < 1e-3 * eps:
            break

    gap = float(np.linalg.norm(r - (c - M_ref @ x))) / eps
    fwd = float(np.linalg.norm(x - y_ref)) / eps
    return (max_xi, max_psi_ku, max_s_sK, max_Phi_r, gap, fwd, k_end)


def main():
    m, n = 400, 80
    print(f"Adversarial eta=0.9 test: m={m}, n={n}")
    print(f"{'case':28s} {'ku':>8s} {'kM':>6s} {'max_xi':>9s} {'max_psi/ku':>10s} {'max_s/sK':>9s} "
          f"{'max_Phi_r':>10s} {'gap/ku':>8s} {'fwd/ku':>8s} {'k':>4s}")
    print("=" * 114)

    for mode in ['geom', 'two_cluster']:
        for kappa in [1e8, 1e11, 1e13]:
            A, _, _, _ = build_problem(m, n, kappa, mode=mode, seed=17)
            Rhat, mu, L, kM = make_distorted_Rhat(A, target_kM=361.0, seed=31)
            ARinv = solve_triangular(Rhat, A.T, lower=False, trans='T').T
            M_ref = ARinv.T @ ARinv
            Minv_ref = np.linalg.inv(M_ref)
            lam, V = np.linalg.eigh(M_ref)
            _, _, Vt_R = np.linalg.svd(Rhat)
            c_Rmin = solve_triangular(Rhat, Vt_R[-1], lower=False, trans='T')
            rng = np.random.default_rng(55)
            b_perp = rng.standard_normal(m)
            c_ls = solve_triangular(Rhat, A.T @ b_perp, lower=False, trans='T')
            eps = kappa * U

            named_c = [
                ('min_eig', V[:, 0]),
                ('max_eig', V[:, -1]),
                ('min+max', V[:, 0] + V[:, -1]),
                ('Rhat_min', c_Rmin),
                ('ls_perp', c_ls),
            ]
            for name, c in named_c:
                res = run_one(A, Rhat, M_ref, Minv_ref, c, eps, kM)
                lbl = f"{mode[:3]}_k{kappa:.0e}_{name}"
                print(f"{lbl:28s} {eps:8.1e} {kM:6.1f} {res[0]:9.2e} {res[1]:10.3f} {res[2]:9.3f} "
                      f"{res[3]:10.6f} {res[4]:8.3f} {res[5]:8.3f} {res[6]:4d}")

            # 50 random RHS worst-case envelope
            w = [0.0] * 6
            wk = 0
            for t in range(50):
                c = rng.standard_normal(n)
                res = run_one(A, Rhat, M_ref, Minv_ref, c, eps, kM)
                for idx in range(6):
                    w[idx] = max(w[idx], res[idx])
                wk = max(wk, res[6])
            lbl = f"{mode[:3]}_k{kappa:.0e}_worst50rand"
            print(f"{lbl:28s} {eps:8.1e} {kM:6.1f} {w[0]:9.2e} {w[1]:10.3f} {w[2]:9.3f} "
                  f"{w[3]:10.6f} {w[4]:8.3f} {w[5]:8.3f} {wk:4d}")
            print("-" * 114)


if __name__ == "__main__":
    main()
