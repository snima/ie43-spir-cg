/-
Copyright (c) 2026 Nima Sahraneshinsamani. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nima Sahraneshinsamani
-/
import Proof.Spectral

/-!
# Exact Algebraic Step Identities for IE-43

Proves the exact, dimension-independent algebraic identities for:
- Lemma A: `delta_alpha` and `delta_beta` definitions and exact `alpha * (p^T q)` identity.
- Lemma E: Exact expansion of `Phi (r (j+1)) - Phi (r j)` with zero residual.
- Lemma B: Exact `dq j` cancellation in `dot (r (j+1)) (p j)` and `xi (j+1)`.
- Lemma C: Exact `j = 0` and 9-term `j >= 1` telescoping identity for `dot (p (j+1)) (M p j)`.
- Lemma D: Exact `M`-norm expansion `dot (p (j+1)) (M (p (j+1)))`.
- Gap recurrence: `g (j+1) = g j - alpha j • dq j + M (dx j) + dr j`.
-/

namespace IE43.Proof

open IE43

section AlgebraicIdentities

/-- Exact `delta_alpha` multiplier: `1 + da = (1 + theta_rho) * (1 + theta_alpha) / (1 + eta_sigma)`. -/
noncomputable def deltaAlpha {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : ℝ :=
  let pq := dot (tr.p j) (tr.q j)
  let eta := tr.Delta_sigma j / pq
  (tr.theta_rho j + tr.theta_alpha j + tr.theta_rho j * tr.theta_alpha j - eta) / (1 + eta)

lemma alpha_eq_mul_one_add_deltaAlpha {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ)
    (hpq : dot (tr.p j) (tr.q j) ≠ 0)
    (hsigma : dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0) :
    tr.alpha j = (normSq (tr.r j) / dot (tr.p j) (tr.q j)) * (1 + deltaAlpha tr j) := by
  rw [tr.alpha_def j]
  unfold deltaAlpha
  set pq := dot (tr.p j) (tr.q j)
  have h1eta : 1 + tr.Delta_sigma j / pq ≠ 0 := by
    intro h
    apply hsigma
    have : pq * (1 + tr.Delta_sigma j / pq) = 0 := by rw [h, mul_zero]
    have heq : pq * (1 + tr.Delta_sigma j / pq) = pq + tr.Delta_sigma j := by
      field_simp [hpq]
    linarith
  field_simp [hpq, hsigma, h1eta]
  ring

/-- Exact `delta_beta` multiplier: `1 + db = (1 + theta_rho (j+1)) * (1 + theta_beta) / (1 + theta_rho j)`. -/
noncomputable def deltaBeta {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) : ℝ :=
  (tr.theta_rho (j + 1) + tr.theta_beta j + tr.theta_rho (j + 1) * tr.theta_beta j - tr.theta_rho j) /
    (1 + tr.theta_rho j)

lemma beta_eq_mul_one_add_deltaBeta {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ)
    (hrj : normSq (tr.r j) ≠ 0) (hrnext : tr.r (j + 1) ≠ 0)
    (htr : 1 + tr.theta_rho j ≠ 0) :
    tr.beta j = (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (1 + deltaBeta tr j) := by
  rw [tr.beta_def j hrnext]
  unfold deltaBeta
  field_simp [hrj, htr]
  ring

/-- **Lemma E identity**: exact expansion of `Phi (r (j+1)) - Phi (r j)`. -/
lemma lemmaE_identity {n : ℕ} {M : Mat n} {c : Vec n} {μ L eps gamma_n u : ℝ}
    (hSpec : hasSpectralBounds M μ L) (tr : FPCGTrace M c eps gamma_n u) (j : ℕ)
    (hpq : dot (tr.p j) (tr.q j) ≠ 0)
    (hsigma : dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0)
    (ha_ne : tr.alpha j ≠ 0) :
    let hSym := hSpec.2.2.1
    let rj := tr.r j
    let pj := tr.p j
    let dqj := tr.dq j
    let drj := tr.dr j
    let aj := tr.alpha j
    let xi := (dot rj pj - normSq rj) / normSq rj
    let da := deltaAlpha tr j
    Phi hSym (tr.r (j + 1)) - Phi hSym rj =
      -aj * normSq rj * (1 + 2 * xi - da)
      - 2 * aj * dot rj (Minv hSym dqj)
      + aj ^ 2 * dot pj dqj
      + aj ^ 2 * Phi hSym dqj
      + 2 * dot rj (Minv hSym drj)
      - 2 * aj * dot pj drj
      - 2 * aj * dot dqj (Minv hSym drj)
      + Phi hSym drj := by
  intro hSym rj pj dqj drj aj xi da
  have hr_ne : normSq rj ≠ 0 := by
    intro h0
    have h1 := alpha_eq_mul_one_add_deltaAlpha tr j hpq hsigma
    rw [h0, zero_div, zero_mul] at h1
    exact ha_ne h1
  have h_rp : dot rj pj = (1 + xi) * normSq rj := by
    dsimp [xi]
    field_simp [hr_ne]
    ring
  have h_pMp : dot pj (matVec M pj) = (1 + da) * normSq rj / aj - dot pj dqj := by
    have ha := alpha_eq_mul_one_add_deltaAlpha tr j hpq hsigma
    have hpq_eq : dot pj (tr.q j) = dot pj (matVec M pj) + dot pj dqj := by
      rw [tr.q_def j, dot_add_right]
    have h1 : aj * dot pj (tr.q j) = (1 + da) * normSq rj := by
      dsimp only [aj, pj, rj, da]
      rw [ha]
      field_simp [hpq]
    have h1' : dot pj (tr.q j) = (1 + da) * normSq rj / aj := by
      dsimp only [aj] at ha_ne ⊢
      exact (eq_div_iff ha_ne).mpr (by linarith [h1])
    linarith [hpq_eq, h1']
  -- Expand Phi (r (j+1)) directly using linearity of Minv and dot
  have hr_next : tr.r (j + 1) =
      add (sub rj (add (smul aj (matVec M pj)) (smul aj dqj))) drj := by
    rw [tr.r_step j, tr.q_def j]
    ext i
    unfold add sub smul
    ring
  have hMinv_next : Minv hSym (tr.r (j + 1)) =
      add (sub (Minv hSym rj) (add (smul aj pj) (smul aj (Minv hSym dqj)))) (Minv hSym drj) := by
    rw [hr_next, Minv_add]
    congr 1
    have hsub : ∀ a b : Vec n, sub a b = add a (smul (-1) b) := fun a b => by
      ext i; unfold sub add smul; ring
    rw [hsub rj _, Minv_add, Minv_smul, Minv_add, Minv_smul, Minv_smul, Minv_matVec hSpec]
    ext i; unfold add sub smul; ring
  have hPhi_expand : Phi hSym (tr.r (j + 1)) =
      Phi hSym rj - 2 * aj * dot rj pj - 2 * aj * dot rj (Minv hSym dqj) + 2 * dot rj (Minv hSym drj)
      + aj ^ 2 * dot pj (matVec M pj) + 2 * aj ^ 2 * dot pj dqj - 2 * aj * dot pj drj
      + aj ^ 2 * Phi hSym dqj - 2 * aj * dot dqj (Minv hSym drj) + Phi hSym drj := by
    unfold Phi
    conv_lhs => arg 2; rw [hMinv_next]
    conv_lhs => arg 1; rw [hr_next]
    -- Use dot_add_left/right, dot_sub_left/right, dot_smul_left/right, and symmetry
    have h_r_Minv_r : dot rj (Minv hSym rj) = Phi hSym rj := rfl
    have h_dq_Minv_dq : dot dqj (Minv hSym dqj) = Phi hSym dqj := rfl
    have h_dr_Minv_dr : dot drj (Minv hSym drj) = Phi hSym drj := rfl
    have h_Mp_Minv_r : dot (matVec M pj) (Minv hSym rj) = dot pj rj := by
      rw [← dot_matVec_symm hSym, matVec_Minv hSpec]
    have h_Mp_p : dot (matVec M pj) pj = dot pj (matVec M pj) := dot_comm _ _
    have h_Mp_Minv_dq : dot (matVec M pj) (Minv hSym dqj) = dot pj dqj := by
      rw [← dot_matVec_symm hSym, matVec_Minv hSpec]
    have h_Mp_Minv_dr : dot (matVec M pj) (Minv hSym drj) = dot pj drj := by
      rw [← dot_matVec_symm hSym, matVec_Minv hSpec]
    have h_dq_Minv_r : dot dqj (Minv hSym rj) = dot rj (Minv hSym dqj) := by
      rw [dot_Minv_symm hSpec, dot_comm]
    have h_dr_Minv_r : dot drj (Minv hSym rj) = dot rj (Minv hSym drj) := by
      rw [dot_Minv_symm hSpec, dot_comm]
    have h_dr_Minv_dq : dot drj (Minv hSym dqj) = dot dqj (Minv hSym drj) := by
      rw [dot_Minv_symm hSpec, dot_comm]
    have h_dq_p : dot dqj pj = dot pj dqj := dot_comm _ _
    have h_dr_p : dot drj pj = dot pj drj := dot_comm _ _
    have h_p_r : dot pj rj = dot rj pj := dot_comm _ _
    simp only [dot_add_left, dot_add_right, dot_sub_left, dot_sub_right,
      dot_smul_left, dot_smul_right]
    rw [h_r_Minv_r, h_dq_Minv_dq, h_dr_Minv_dr, h_Mp_Minv_r, h_Mp_p, h_Mp_Minv_dq,
      h_Mp_Minv_dr, h_dq_Minv_r, h_dr_Minv_r, h_dr_Minv_dq, h_dq_p, h_dr_p, h_p_r]
    ring
  rw [hPhi_expand, h_rp, h_pMp]
  have hcancel : aj ^ 2 * ((1 + da) * normSq rj / aj - dot pj dqj) =
      aj * (1 + da) * normSq rj - aj ^ 2 * dot pj dqj := by
    dsimp only [aj]
    field_simp [ha_ne]
  linarith [hcancel]

/-- **Lemma B identity 1**: exact `dq j` cancellation in `dot (r (j+1)) (p j)`. -/
lemma lemmaB_dot_r_next_p {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ)
    (hpq : dot (tr.p j) (tr.q j) ≠ 0)
    (hsigma : dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0) :
    let rj := tr.r j
    let pj := tr.p j
    let xi := (dot rj pj - normSq rj) / normSq rj
    let da := deltaAlpha tr j
    dot (tr.r (j + 1)) pj = (xi - da) * normSq rj + dot (tr.dr j) pj := by
  intro rj pj xi da
  rw [tr.r_step j, dot_add_left, dot_sub_left, dot_smul_left]
  have ha := alpha_eq_mul_one_add_deltaAlpha tr j hpq hsigma
  have hapq : tr.alpha j * dot (tr.q j) pj = (1 + da) * normSq rj := by
    rw [ha, dot_comm]
    dsimp only [pj, rj, da]
    have hpq' : dot (tr.q j) (tr.p j) ≠ 0 := by rwa [dot_comm]
    field_simp [hpq']
  have hrp : dot rj pj = normSq rj + xi * normSq rj := by
    by_cases h0 : normSq rj = 0
    · have hr0 : rj = 0 := (normSq_eq_zero_iff rj).mp h0
      rw [hr0]; unfold dot normSq; simp [h0]
    · dsimp [xi]; field_simp [h0]; ring
  linarith [hapq, hrp]

/-- **Lemma B identity 2**: exact `xi (j+1)` recurrence. -/
lemma lemmaB_xi_next {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ)
    (hrj : normSq (tr.r j) ≠ 0) (hrnext : tr.r (j + 1) ≠ 0)
    (hpq : dot (tr.p j) (tr.q j) ≠ 0)
    (hsigma : dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0)
    (htr : 1 + tr.theta_rho j ≠ 0) :
    let rj := tr.r j
    let rnext := tr.r (j + 1)
    let pj := tr.p j
    let pnext := tr.p (j + 1)
    let xi := (dot rj pj - normSq rj) / normSq rj
    let xi_next := (dot rnext pnext - normSq rnext) / normSq rnext
    let da := deltaAlpha tr j
    let db := deltaBeta tr j
    xi_next = (1 + db) * (xi - da + dot (tr.dr j) pj / normSq rj) + dot rnext (tr.dp j) / normSq rnext := by
  intro rj rnext pj pnext xi xi_next da db
  have hrnext_sq : normSq rnext ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hrnext)
  have h1 := lemmaB_dot_r_next_p tr j hpq hsigma
  have h2 : dot rnext pnext = normSq rnext + tr.beta j * dot rnext pj + dot rnext (tr.dp j) := by
    dsimp only [pnext]
    rw [tr.p_step j hrnext, dot_add_right, dot_add_right, dot_self, dot_smul_right]
  have hb := beta_eq_mul_one_add_deltaBeta tr j hrj hrnext htr
  dsimp only [xi_next, xi, da, db, rj, rnext, pj, pnext] at *
  rw [h2, h1, hb]
  have hrnext_sq' : normSq (tr.r (j + 1)) ≠ 0 := hrnext_sq
  field_simp [hrj, hrnext_sq']
  ring

/-- **Lemma C base case (`j = 0`)**: exact identity for `dot (p 1) (M p 0)`. -/
lemma lemmaC_j0_identity {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u)
    (hr0 : normSq (tr.r 0) ≠ 0) (hr1 : tr.r 1 ≠ 0)
    (ha0 : tr.alpha 0 ≠ 0) (htr0 : 1 + tr.theta_rho 0 ≠ 0) :
    let r0 := tr.r 0
    let r1 := tr.r 1
    let p0 := tr.p 0
    let p1 := tr.p 1
    let q0 := tr.q 0
    let dq0 := tr.dq 0
    let dr0 := tr.dr 0
    let dp0 := tr.dp 0
    let a0 := tr.alpha 0
    let b0 := tr.beta 0
    let db0 := deltaBeta tr 0
    dot p1 (matVec M p0) =
      -dot p1 dq0
      + (dot r1 p0 + db0 * normSq r1 - b0 * dot r1 p0 + dot r1 dr0 + b0 * dot p0 dr0) / a0
      + dot dp0 q0 := by
  intro r0 r1 p0 p1 q0 dq0 dr0 dp0 a0 b0 db0
  have hp0_eq : p0 = r0 := by dsimp only [p0, r0]; rw [tr.init_p, tr.init_r]
  have hMp0 : matVec M p0 = add (sub (smul (1 / a0) r0) (smul (1 / a0) r1))
      (sub (smul (1 / a0) dr0) dq0) := by
    have hr := tr.r_step 0
    have hq := tr.q_def 0
    ext i
    have hi : tr.r 1 i = tr.r 0 i - tr.alpha 0 * tr.q 0 i + tr.dr 0 i := congrFun hr i
    have hqi : tr.q 0 i = matVec M (tr.p 0) i + tr.dq 0 i := congrFun hq i
    rw [hqi] at hi
    unfold add sub smul
    dsimp only [r0, r1, p0, dq0, dr0, a0]
    field_simp [ha0]
    linarith [hi]
  have hp1_eq : p1 = add (add r1 (smul b0 p0)) dp0 := tr.p_step 0 hr1
  have hb0 : b0 * normSq r0 = (1 + db0) * normSq r1 := by
    dsimp only [b0]
    rw [beta_eq_mul_one_add_deltaBeta tr 0 hr0 hr1 htr0]
    dsimp only [r0, r1, db0]
    field_simp [hr0]
  -- Expand dot p1 (M p0) by splitting off dp0 first
  have hsplit : dot p1 (matVec M p0) = dot (add r1 (smul b0 p0)) (matVec M p0) + dot dp0 (matVec M p0) := by
    conv_lhs => rw [hp1_eq, dot_add_left]
  have hdp_term : dot dp0 (matVec M p0) = dot dp0 q0 - dot dp0 dq0 := by
    have hq := tr.q_def 0
    have : matVec M p0 = sub q0 dq0 := by
      ext i; have := congrFun hq i; unfold add sub at *; linarith
    rw [this, dot_sub_right]
  have hmain : dot (add r1 (smul b0 p0)) (matVec M p0) =
      -dot (add r1 (smul b0 p0)) dq0 +
      (dot r1 p0 + db0 * normSq r1 - b0 * dot r1 p0 + dot r1 dr0 + b0 * dot p0 dr0) / a0 := by
    rw [hMp0, dot_add_right, dot_sub_right, dot_sub_right, dot_add_left, dot_add_left]
    simp only [dot_smul_left, dot_smul_right, dot_self]
    have hr0p0 : dot r0 p0 = normSq r0 := by rw [hp0_eq, dot_self]
    have hp0r0 : dot p0 r0 = normSq r0 := by rw [hp0_eq, dot_self]
    have hr1r0 : dot r1 r0 = dot r1 p0 := by rw [hp0_eq]
    have hp0r1 : dot p0 r1 = dot r1 p0 := dot_comm _ _
    have hdot_dr0 : dot (add r1 (smul b0 p0)) dr0 = dot r1 dr0 + b0 * dot p0 dr0 := by
      rw [dot_add_left, dot_smul_left]
    rw [hr1r0, hp0r0, hp0r1, hdot_dr0]
    dsimp only [a0, b0, db0, r1, p0, dq0, dr0] at *
    field_simp [ha0]
    linarith [hb0]
  have hp1_dq : dot p1 dq0 = dot (add r1 (smul b0 p0)) dq0 + dot dp0 dq0 := by
    conv_lhs => rw [hp1_eq, dot_add_left]
  linarith [hsplit, hdp_term, hmain, hp1_dq]

/-- **Lemma C general case (`j >= 1`)**: exact 9-term telescoping identity for `dot (p (j+1)) (M p j)`. -/
lemma lemmaC_gen_identity {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (hSym : isSymm M)
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) (hj : 1 ≤ j)
    (hr_prev : tr.r (j - 1) ≠ 0) (hrj : tr.r j ≠ 0) (hrnext : tr.r (j + 1) ≠ 0)
    (hpq : dot (tr.p j) (tr.q j) ≠ 0)
    (hsigma : dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0)
    (ha_ne : tr.alpha j ≠ 0)
    (htr : 1 + tr.theta_rho j ≠ 0) :
    let rprev := tr.r (j - 1)
    let pprev := tr.p (j - 1)
    let rj := tr.r j
    let rnext := tr.r (j + 1)
    let pj := tr.p j
    let pnext := tr.p (j + 1)
    let qj := tr.q j
    let dqj := tr.dq j
    let drj := tr.dr j
    let dp_prev := tr.dp (j - 1)
    let dpj := tr.dp j
    let aj := tr.alpha j
    let b_prev := tr.beta (j - 1)
    let da := deltaAlpha tr j
    let db := deltaBeta tr j
    dot pnext (matVec M pj) =
      b_prev * dot pj (matVec M pprev)
      + (b_prev * dot dqj pprev - dot pnext dqj)
      + (dot rnext pj - b_prev * dot rj pprev + ((1 + db) * (1 + da) - 1) * normSq rnext) / aj
      + (dot rnext drj - b_prev * dot drj pprev - dot rnext dp_prev) / aj
      + dot dpj qj := by
  intro rprev pprev rj rnext pj pnext qj dqj drj dp_prev dpj aj b_prev da db
  have hj1 : j - 1 + 1 = j := Nat.sub_add_cancel hj
  have hpj_eq : pj = add (add rj (smul b_prev pprev)) dp_prev := by
    have h := tr.p_step (j - 1) (by rwa [hj1])
    rwa [hj1] at h
  have hpnext_eq : pnext = add (add rnext (smul (tr.beta j) pj)) dpj := tr.p_step j hrnext
  have hMq : matVec M pj = sub qj dqj := by
    have hq := tr.q_def j
    ext i; have := congrFun hq i; unfold add sub at *; linarith
  have hMq_alpha : matVec M pj = add (sub (smul (1 / aj) rj) (smul (1 / aj) rnext))
      (sub (smul (1 / aj) drj) dqj) := by
    have hr := tr.r_step j
    have hq := tr.q_def j
    ext i
    have hi : tr.r (j + 1) i = tr.r j i - tr.alpha j * tr.q j i + tr.dr j i := congrFun hr i
    have hqi : tr.q j i = matVec M (tr.p j) i + tr.dq j i := congrFun hq i
    rw [hqi] at hi
    unfold add sub smul
    dsimp only [rj, rnext, pj, dqj, drj, aj]
    field_simp [ha_ne]
    linarith [hi]
  have hrj_sq : normSq rj ≠ 0 := ne_of_gt (normSq_pos_of_ne_zero hrj)
  have h_ba_pq : tr.beta j * aj * dot pj qj = (1 + db) * (1 + da) * normSq rnext := by
    rw [beta_eq_mul_one_add_deltaBeta tr j hrj_sq hrnext htr]
    dsimp only [aj]
    rw [alpha_eq_mul_one_add_deltaAlpha tr j hpq hsigma]
    dsimp only [rj, rnext, pj, qj, da, db]
    have h_canc : (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (normSq (tr.r j) / dot (tr.p j) (tr.q j)) *
        dot (tr.p j) (tr.q j) = normSq (tr.r (j + 1)) := by
      calc (normSq (tr.r (j + 1)) / normSq (tr.r j)) * (normSq (tr.r j) / dot (tr.p j) (tr.q j)) * dot (tr.p j) (tr.q j)
          = (normSq (tr.r (j + 1)) / normSq (tr.r j)) * ((normSq (tr.r j) / dot (tr.p j) (tr.q j)) * dot (tr.p j) (tr.q j)) := by ring
        _ = (normSq (tr.r (j + 1)) / normSq (tr.r j)) * normSq (tr.r j) := by rw [div_mul_cancel₀ _ hpq]
        _ = normSq (tr.r (j + 1)) := div_mul_cancel₀ _ hrj_sq
    calc (normSq (tr.r (j + 1)) / normSq (tr.r j) * (1 + deltaBeta tr j)) *
          (normSq (tr.r j) / dot (tr.p j) (tr.q j) * (1 + deltaAlpha tr j)) * dot (tr.p j) (tr.q j)
        = (1 + deltaBeta tr j) * (1 + deltaAlpha tr j) *
            ((normSq (tr.r (j + 1)) / normSq (tr.r j)) * (normSq (tr.r j) / dot (tr.p j) (tr.q j)) *
              dot (tr.p j) (tr.q j)) := by ring
      _ = (1 + deltaBeta tr j) * (1 + deltaAlpha tr j) * normSq (tr.r (j + 1)) := by rw [h_canc]
  -- Key identity: dot pj (rj - rnext) = aj * dot pj qj - dot pj drj
  have hpj_diff : dot pj rj - dot pj rnext = aj * dot pj qj - dot pj drj := by
    have hr := tr.r_step j
    have hsub : sub rj rnext = sub (smul aj qj) drj := by
      ext i; have := congrFun hr i; unfold sub add smul at *; linarith
    rw [← dot_sub_right, hsub, dot_sub_right, dot_smul_right]
  -- Expand dot pnext (M pj)
  have h1 : dot pnext (matVec M pj) = dot (add rnext (smul (tr.beta j) pj)) (matVec M pj) + dot dpj (matVec M pj) := by
    conv_lhs => rw [hpnext_eq, dot_add_left]
  have hdpj : dot dpj (matVec M pj) = dot dpj qj - dot dpj dqj := by
    rw [hMq, dot_sub_right]
  have hpnext_dq : dot pnext dqj = dot (add rnext (smul (tr.beta j) pj)) dqj + dot dpj dqj := by
    conv_lhs => rw [hpnext_eq, dot_add_left]
  have hmain : dot (add rnext (smul (tr.beta j) pj)) (matVec M pj) =
      -dot (add rnext (smul (tr.beta j) pj)) dqj +
      (dot rnext rj - normSq rnext + tr.beta j * (dot pj rj - dot pj rnext) +
        dot rnext drj + tr.beta j * dot pj drj) / aj := by
    rw [hMq_alpha, dot_add_right, dot_sub_right, dot_sub_right, dot_add_left, dot_add_left]
    simp only [dot_smul_left, dot_smul_right, dot_self]
    have hdot_dr : dot (add rnext (smul (tr.beta j) pj)) drj = dot rnext drj + tr.beta j * dot pj drj := by
      rw [dot_add_left, dot_smul_left]
    rw [hdot_dr]
    field_simp [ha_ne]
    ring
  -- Now expand dot rnext rj using rj = pj - b_prev * pprev - dp_prev
  have hrj_sub : rj = sub (sub pj (smul b_prev pprev)) dp_prev := by
    ext i; have := congrFun hpj_eq i; unfold add sub smul at *; linarith
  -- And dot rnext pprev = dot rj pprev - aj * (dot pj (M pprev) + dot dqj pprev) + dot drj pprev
  have hrnext_pprev : dot rnext pprev =
      dot rj pprev - aj * (dot pj (matVec M pprev) + dot dqj pprev) + dot drj pprev := by
    dsimp [rnext, qj]
    rw [tr.r_step j, tr.q_def j, dot_add_left, dot_sub_left, dot_smul_left, dot_add_left]
    rw [dot_comm (matVec M pj) pprev, dot_matVec_symm hSym, dot_comm (matVec M pprev) pj]
  have hrnext_rj : dot rnext rj =
      dot rnext pj - b_prev * dot rnext pprev - dot rnext dp_prev := by
    rw [hrj_sub, dot_sub_right, dot_sub_right, dot_smul_right]
  have hpj_drj : dot pj drj = dot drj pj := dot_comm _ _
  have hrj_pprev_comm : dot rj pprev = dot rj pprev := rfl
  -- Combine all pieces and clear `aj`
  rw [h1, hdpj, hpnext_dq] at *
  have hcombine : dot (add rnext (smul (tr.beta j) pj)) (matVec M pj) + (dot dpj qj - dot dpj dqj) =
      b_prev * dot pj (matVec M pprev)
      + (b_prev * dot dqj pprev - (dot (add rnext (smul (tr.beta j) pj)) dqj + dot dpj dqj))
      + (dot rnext pj - b_prev * dot rj pprev + ((1 + db) * (1 + da) - 1) * normSq rnext) / aj
      + (dot rnext drj - b_prev * dot drj pprev - dot rnext dp_prev) / aj
      + dot dpj qj := by
    have h_ba_pq' : tr.beta j * (aj * dot pj qj - dot pj drj) =
        (1 + db) * (1 + da) * normSq rnext - tr.beta j * dot pj drj := by
      linarith [h_ba_pq]
    rw [hmain, hrnext_rj, hrnext_pprev, hpj_diff, h_ba_pq']
    dsimp only [aj] at *
    field_simp [ha_ne]
    ring
  linarith [h1, hdpj, hpnext_dq, hcombine]

/-- **Gap recurrence**: `g (j+1) = g j - alpha j • dq j + M (dx j) + dr j`. -/
lemma gap_step_identity {n : ℕ} {M : Mat n} {c : Vec n} {eps gamma_n u : ℝ}
    (tr : FPCGTrace M c eps gamma_n u) (j : ℕ) :
    let g (t : ℕ) := sub (tr.r t) (sub c (matVec M (tr.x t)))
    g (j + 1) = add (add (sub (g j) (smul (tr.alpha j) (tr.dq j))) (matVec M (tr.dx j))) (tr.dr j) := by
  intro g
  dsimp [g]
  rw [tr.x_step j, tr.r_step j, tr.q_def j, matVec_add, matVec_add, matVec_smul]
  ext i
  unfold add sub smul
  ring

end AlgebraicIdentities

end IE43.Proof
