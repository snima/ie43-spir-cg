/- Authors: Nima Sahraneshinsamani -/
import Proof.CutoffBound

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 1500000
variable {m n H : ℕ}

abbrev Rect (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

structure Rotation (Y : Mat m) (l : Vec m) where
  B : Mat m
  left : Bᵀ * B = 1
  right : B * Bᵀ = 1
  eig : Y * B = B * diagonal l
  dual : Bᵀ * Y = diagonal l * Bᵀ

def diagonalize {Y : Mat m} (hs : isSymm Y) :
    Rotation Y (isSymm_isHermitian hs).eigenvalues := by
  let h := isSymm_isHermitian hs
  let B : Mat m := h.eigenvectorUnitary
  have he : Y * B = B * diagonal h.eigenvalues := by
    ext i j
    rw [mul_diagonal,mul_apply]
    have e := congrFun (h.mulVec_eigenvectorBasis j) i
    simpa [B,Matrix.IsHermitian.eigenvectorUnitary_apply,mulVec,dotProduct,mul_comm] using e
  refine ⟨B, ?_, ?_, he, ?_⟩
  · simpa [B,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      h.eigenvectorUnitary.property.1
  · simpa [B,star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial] using
      h.eigenvectorUnitary.property.2
  · have hY : Yᵀ = Y := by ext i j; exact hs j i
    simpa [transpose_mul,hY] using congrArg Matrix.transpose he

lemma sq_dot (x : Vec H) : normSq x = x ⬝ᵥ x := by simp [normSq,dotProduct,sq]

lemma ortho_dot {Q : Mat H} (hq : Qᵀ * Q = 1) (x y : Vec H) :
    dot (Q *ᵥ x) (Q *ᵥ y) = dot x y := by
  change (Q *ᵥ x) ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ y
  rw [dotProduct_mulVec,vecMul_mulVec,hq,vecMul_one]

lemma ortho_norm {Q : Mat H} (hq : Qᵀ * Q = 1) (x : Vec H) :
    normSq (Q *ᵥ x) = normSq x := by
  rw [sq_dot,sq_dot]; exact ortho_dot hq x x

lemma fro_trace (E : Rect m H) : ∑ i, normSq (E i) = (E*Eᵀ).trace := by
  simp [normSq,trace,diag_apply,mul_apply,sq]

lemma ortho_fro {P : Mat m} {Q : Mat H} (hp : P * Pᵀ = 1) (hq : Q * Qᵀ = 1)
    (E : Rect m H) : ∑ i, normSq ((Pᵀ * E * Q) i) = ∑ i, normSq (E i) := by
  rw [fro_trace,fro_trace,transpose_mul,transpose_mul,transpose_transpose]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Q,hq,Matrix.one_mul,
    ← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,hp,
    Matrix.one_mul]

def dropCol (E : Rect m H) (d : Fin H) : Rect m H :=
  Matrix.of fun i j => if j = d then 0 else E i j

lemma drop_rank_one (P : Mat m) (Q : Mat H) (E : Rect m H) (d : Fin H) (i : Fin m) (j : Fin H) :
    (Pᵀ * E * Q) i j = (Pᵀ * dropCol E d * Q) i j + (Pᵀ * E) i d * Q d j := by
  have h : ∀ k, (Pᵀ * dropCol E d) i k = if k = d then 0 else (Pᵀ * E) i k := by
    intro k
    by_cases hk : k = d <;> simp [mul_apply,dropCol,hk]
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => lhs; rw [Matrix.mul_apply]
  have hs : ∑ k, (if k = d then (Pᵀ * E) i k * Q k j else 0) = (Pᵀ * E) i d * Q d j := by simp
  rw [← hs]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = d <;> simp [h,hk]

lemma rotate_defect {Y : Mat m} {T : Mat H} {l : Vec m} {t : Vec H}
    (P : Rotation Y l) (Q : Rotation T t) (X : Rect m H) (d : Fin H) (i : Fin m) (j : Fin H) :
    (l i-t j)*(P.Bᵀ * X * Q.B) i j =
      (P.Bᵀ * dropCol (Y*X-X*T) d * Q.B) i j + (P.Bᵀ * (Y*X-X*T)) i d * Q.B d j := by
  rw [← drop_rank_one]
  have h : P.Bᵀ * (Y*X-X*T) * Q.B =
      diagonal l * (P.Bᵀ * X * Q.B) - (P.Bᵀ * X * Q.B) * diagonal t := by
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc P.Bᵀ Y,P.dual]
    simp only [Matrix.mul_assoc,Q.eig]
  rw [h,Matrix.sub_apply,diagonal_mul,mul_diagonal]
  ring

lemma row_orth {Q : Mat H} (hq : Q * Qᵀ = 1) (i j : Fin H) :
    dot (Q i) (Q j) = if i = j then 1 else 0 := by
  simpa [dot,Matrix.mul_apply,one_apply] using congrArg (fun A : Mat H => A i j) hq

lemma eigen_box {T : Mat H} (hs : isSymm T)
    (bounds : ∀ w : Vec H, 0 ≤ dot w (matVec T w) ∧ dot w (matVec T w) ≤ 225*normSq w)
    (i : Fin H) : (isSymm_isHermitian hs).eigenvalues i ∈ Set.Icc (0:ℝ) 225 := by
  let h := isSymm_isHermitian hs
  let v : Vec H := (h.eigenvectorBasis i).ofLp
  have hv : normSq v = 1 := by
    have e := row_orth (Q := (diagonalize hs).Bᵀ) (by rw [transpose_transpose]; exact (diagonalize hs).left) i i
    simp only [ite_true,eq_self] at e
    rw [sq_dot]
    exact e
  have he : matVec T v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  have hd : dot v (matVec T v) = h.eigenvalues i := by
    rw [he]
    change v ⬝ᵥ (h.eigenvalues i • v) = _
    rw [dotProduct_smul,← sq_dot,hv,smul_eq_mul,mul_one]
  simpa [hd,hv,Set.mem_Icc] using bounds v

lemma gram_of_matrix (V : Rect n H) (U : Mat H) (h : Vᵀ*V = 1+U+Uᵀ) (w : Vec H) :
    normSq (V *ᵥ w) = normSq w + 2*dot w (U *ᵥ w) := by
  rw [sq_dot,sq_dot,dotProduct_mulVec,vecMul_mulVec,h,← dotProduct_mulVec,
    add_mulVec,add_mulVec,one_mulVec,dotProduct_add,dotProduct_add,
    mulVec_transpose,dotProduct_comm (w) (w ᵥ* U),← dotProduct_mulVec]
  change _ = _ + 2*(w ⬝ᵥ U *ᵥ w)
  ring

def makeFrame {M : Mat n} {T : Mat H} {l : Vec n} {t : Vec H} {J : ℝ}
    (P : Rotation M l) (Q : Rotation T t) (V : Rect n H) (U : Mat H) (o d : Fin H)
    (gram : Vᵀ*V = 1+U+Uᵀ) (zero : U *ᵥ Pi.single o 1 = 0)
    (ev : ∑ i, normSq (dropCol (M*V-V*T) d i) ≤ J^2)
    (eu : ∑ i, normSq (dropCol (T*U-U*T) d i) ≤ J^2) :
    Frame l t (Q.B o) (Q.B d) J := by
  have hq : (Q.Bᵀ)ᵀ * Q.Bᵀ = 1 := by rw [transpose_transpose,Q.right]
  have hp : (P.Bᵀ)ᵀ * P.Bᵀ = 1 := by rw [transpose_transpose,P.right]
  refine ⟨P.Bᵀ*V*Q.B,Q.Bᵀ*U*Q.B,P.Bᵀ*dropCol (M*V-V*T) d*Q.B,
    Q.Bᵀ*dropCol (T*U-U*T) d*Q.B,fun i => (P.Bᵀ*(M*V-V*T)) i d,
    fun i => (Q.Bᵀ*(T*U-U*T)) i d,?_,?_,?_,rotate_defect P Q V d,rotate_defect Q Q U d,?_,?_⟩
  · rw [← dot_self]; simpa using row_orth Q.right o o
  · intro i
    have h : Q.B *ᵥ Q.B o = Pi.single o 1 := by
      ext k
      change dot (Q.B k) (Q.B o) = _
      rw [row_orth Q.right,Pi.single_apply]
    change ((Q.Bᵀ*U*Q.B) *ᵥ Q.B o) i = 0
    rw [← mulVec_mulVec,h,← mulVec_mulVec,zero,mulVec_zero]; rfl
  · intro w
    change normSq ((P.Bᵀ*V*Q.B) *ᵥ w) = normSq w + 2*dot w ((Q.Bᵀ*U*Q.B) *ᵥ w)
    simp only [← mulVec_mulVec,ortho_norm hp]
    have h := gram_of_matrix V U gram (Q.B *ᵥ w)
    rw [ortho_norm Q.left] at h
    rw [h]
    have e := ortho_dot hq (Q.B *ᵥ w) (U *ᵥ Q.B *ᵥ w)
    rw [mulVec_mulVec w,Q.left,one_mulVec] at e
    rw [e]
  · rw [ortho_fro P.right Q.right]; exact ev
  · rw [ortho_fro Q.right Q.right]; exact eu

def physicalWitness {M : Mat n} {r : ℕ → Vec n} {τ : ℝ}
    (spec : hasSpectralBounds M (1/4) 105)
    (T : Mat (height n)) (V : Rect n (height n)) (U : Mat (height n))
    (o d : Fin (height n)) (ho : o.val = 0) (hd : d.val = 30*n)
    (sym : isSymm T) (band : ∀ i j : Fin (height n), j.val+1 < i.val → T i j = 0)
    (box : ∀ w, 0 ≤ dot w (matVec T w) ∧ dot w (matVec T w) ≤ 225*normSq w)
    (gram : Vᵀ*V = 1+U+Uᵀ) (zero : U *ᵥ Pi.single o 1 = 0)
    (ev : ∑ i, normSq (dropCol (M*V-V*T) d i) ≤ (defectBudget n τ)^2)
    (eu : ∑ i, normSq (dropCol (T*U-U*T) d i) ≤ (defectBudget n τ)^2)
    (ker : T *ᵥ reciprocal n r = 0) (hr : r 0 ≠ 0) : Witness n r τ := by
  let P := diagonalize spec.2.2.1
  let Q := diagonalize sym
  let h := reciprocal n r
  have hq : (Q.Bᵀ)ᵀ * Q.Bᵀ = 1 := by rw [transpose_transpose,Q.right]
  refine ⟨_,_,Q.B o,Q.B d,Q.Bᵀ *ᵥ h,eigenvalue_bounds spec,eigen_box sym box,
    makeFrame P Q V U o d gram zero ev eu,?_,?_,?_,ortho_norm hq h⟩
  · apply band_of_tridiagonal o d ho hd band
    · intro i j
      have eq := congrArg (fun A : Mat (height n) => A i j) Q.eig.symm
      rw [Matrix.mul_diagonal,Matrix.mul_apply] at eq
      exact eq
    · intro i hi
      simp [row_orth Q.right,hi]
  · intro j
    have e := congrArg (fun A : Mat (height n) => A *ᵥ h) Q.dual
    change T *ᵥ h = 0 at ker
    simp only [← mulVec_mulVec,ker,mulVec_zero] at e
    simpa only [mulVec_diagonal,Pi.zero_apply] using congrFun e.symm j
  · change (Q.Bᵀ *ᵥ h) ⬝ᵥ Q.B o = 1
    rw [dotProduct_comm]
    change (Q.B *ᵥ Q.Bᵀ *ᵥ h) o = 1
    rw [mulVec_mulVec,Q.right,one_mulVec]
    unfold h reciprocal
    rw [ho,div_self (mt (norm_eq_zero_iff _).mp hr)]

end IE43.Cutoff
