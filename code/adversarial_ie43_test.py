"""
Adversarial falsification test for IE-43 at eta = 0.9 (kappa_2(M) ~ 361), m=400, n=80,
across kappa_2(A) in {1.0, 1e4, 1e8, 1e12, 1e14} and 5 adversarial RHS vectors c.
Checks every intermediate invariant of the Telescoping-Lyapunov proof at every step.
"""
import numpy as np
from scipy.linalg import solve_triangular
from stress_test_ie43 import build_problem, apply_M_4factor_fp64, U
from test_high_eta_lyapunov import make_distorted_Rhat


def make_adversarial_rhs(A, Rhat, M_ref, rng):
    """Return 5 adversarial unit-norm RHS vectors c."""
    _, V = np.linalg.eigh(M_ref)  # sorted ascending
    v_min_M = V[:, 0]
    v_max_M = V[:, -1]
    v_mix_M = (v_min_M + v_max_M) / np.sqrt(2.0)

    # Vector maximizing 4-factor apply error: c aligned with Rhat^T v_min(A)
    _, _, Vt_A = np.linalg.svd(A, full_matrices=False)
    v_min_A = Vt_A[-1, :]
    v_apply = Rhat.T @ v_min_A
    v_apply /= np.linalg.norm(v_apply)

    v_rand = rng.standard_normal(A.shape[1])
    v_rand /= np.linalg.norm(v_rand)

    return {
        "v_min_M": v_min_M,
        "v_max_M": v_max_M,
        "v_mix_M": v_mix_M,
        "RhatT_vminA": v_apply,
        "random": v_rand,
    }


def run_case(A, Rhat, M_ref, Minv_ref, mu, L, kM, kappa, rhs_name, c):
    n = A.shape[1]
    y_ref = np.linalg.solve(M_ref, c)
    eps_scale = kappa * U

    x = np.zeros(n)
    r = c.copy()
    p = r.copy()
    rr = float(r @ r)
    Phi = float(r @ (Minv_ref @ r))

    max_xi = 0.0
    max_psi_ratio = 0.0  # |psi| / (mu / 4)
    max_pM_ratio = 0.0   # ||p||_M / (sqrt(2*L) * ||r||)
    max_s_ratio = 0.0    # s / sqrt(2*kM)
    max_Phi_ratio = 0.0  # Phi_{j+1} / Phi_j
    max_x_ratio = 0.0    # ||x|| / (3 * ||c|| / mu)

    gamma_theo = 1.0 / (6.0 * kM)
    phi_bound_theo = 1.0 - gamma_theo

    k_end = 0
    for j in range(1, 501):
        pM = np.sqrt(float(p @ (M_ref @ p)))
        r_norm = np.sqrt(rr)
        max_pM_ratio = max(max_pM_ratio, pM / (np.sqrt(2.0 * L) * r_norm))
        max_s_ratio = max(max_s_ratio, (np.linalg.norm(p) / r_norm) / np.sqrt(2.0 * kM))
        max_x_ratio = max(max_x_ratio, np.linalg.norm(x) / (3.0 * np.linalg.norm(c) / mu))

        q = apply_M_4factor_fp64(A, Rhat, p)
        pq = float(p @ q)
        alpha = rr / pq
        x_new = x + alpha * p
        r_new = r - alpha * q
        rr_new = float(r_new @ r_new)
        if rr_new == 0.0:
            x, r, rr = x_new, r_new, rr_new
            k_end = j
            break

        beta = rr_new / rr
        p_new = r_new + beta * p

        Phi_new = float(r_new @ (Minv_ref @ r_new))
        xi = abs(float(r_new @ p_new) - rr_new) / rr_new
        psi = abs(float(p_new @ (M_ref @ p))) / rr

        max_xi = max(max_xi, xi)
        max_psi_ratio = max(max_psi_ratio, psi / (mu / 4.0))
        if Phi > 1e-26:
            max_Phi_ratio = max(max_Phi_ratio, Phi_new / Phi)

        x, r, p, rr, Phi = x_new, r_new, p_new, rr_new, Phi_new
        k_end = j
        if np.sqrt(rr_new) < 1e-3 * max(eps_scale, U):
            break

    gap = float(np.linalg.norm(r - (c - M_ref @ x)))
    fwd = float(np.linalg.norm(x - y_ref))
    ku_floor = max(eps_scale, U)

    violations = []
    if max_xi > 1.0 / 8.0:
        violations.append(f"xi={max_xi:.3e}>0.125")
    if max_psi_ratio > 1.0:
        violations.append(f"psi_ratio={max_psi_ratio:.3e}>1")
    if max_pM_ratio > 1.0:
        violations.append(f"pM_ratio={max_pM_ratio:.3f}>1")
    if max_s_ratio > 1.0:
        violations.append(f"s_ratio={max_s_ratio:.3f}>1")
    if max_Phi_ratio > phi_bound_theo:
        violations.append(f"Phi_ratio={max_Phi_ratio:.6f}>{phi_bound_theo:.6f}")
    if max_x_ratio > 1.0:
        violations.append(f"x_ratio={max_x_ratio:.3f}>1")

    return {
        "rhs": rhs_name,
        "k_end": k_end,
        "max_xi": max_xi,
        "max_psi_r": max_psi_ratio,
        "max_pM_r": max_pM_ratio,
        "max_s_r": max_s_ratio,
        "max_Phi_r": max_Phi_ratio,
        "phi_bound": phi_bound_theo,
        "max_x_r": max_x_ratio,
        "gap_ku": gap / ku_floor,
        "fwd_ku": fwd / ku_floor,
        "violations": violations,
    }


def main():
    m, n = 400, 80
    target_kM = 360.0
    rng = np.random.default_rng(2026)

    print(f"Adversarial test: m={m}, n={n}, target_kM={target_kM} (eta=0.9)")
    print(f"{'kappa':>7s} {'rhs':12s} {'k':>4s} {'max_xi':>9s} {'psi/(u/4)':>10s} {'pM/b':>6s} "
          f"{'Phi_r':>8s} {'x/b':>6s} {'gap/ku':>8s} {'fwd/ku':>8s} {'status'}")
    print("=" * 105)

    total_violations = 0
    for kappa in [1.0, 1e4, 1e8, 1e12, 1e14]:
        A, _, _, _ = build_problem(m, n, kappa, mode="geom", seed=31)
        Rhat, mu, L, kM = make_distorted_Rhat(A, target_kM=target_kM, seed=41)
        ARinv = solve_triangular(Rhat, A.T, lower=False, trans="T").T
        M_ref = ARinv.T @ ARinv
        Minv_ref = np.linalg.inv(M_ref)

        rhs_dict = make_adversarial_rhs(A, Rhat, M_ref, rng)
        for rhs_name, c in rhs_dict.items():
            res = run_case(A, Rhat, M_ref, Minv_ref, mu, L, kM, kappa, rhs_name, c)
            st = "PASS" if not res["violations"] else "FAIL:" + ",".join(res["violations"])
            if res["violations"]:
                total_violations += 1
            print(f"{kappa:7.0e} {rhs_name:12s} {res['k_end']:4d} {res['max_xi']:9.2e} "
                  f"{res['max_psi_r']:10.2e} {res['max_pM_r']:6.3f} {res['max_Phi_r']:8.5f} "
                  f"{res['max_x_r']:6.3f} {res['gap_ku']:8.3f} {res['fwd_ku']:8.3f} {st}")

    print("-" * 105)
    print(f"Total invariant violations across 25 adversarial cases: {total_violations}")
    assert total_violations == 0, f"Detected {total_violations} invariant violations!"


if __name__ == "__main__":
    main()
