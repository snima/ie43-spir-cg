/- Authors: Nima Sahraneshinsamani -/
import Proof.Algorithm

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 1500000
variable {m n d : ℕ} {A : Rect m n} {R : Mat n} {s₀ κ u b : ℝ}

def pre (A : Rect m n) (R : Mat n) := A * R⁻¹
def normal (A : Rect m n) (R : Mat n) := (pre A R)ᵀ * pre A R

lemma norm_diff (x y : Vec n) : norm x ≤ norm y + norm (sub x y) := by
  have h : add y (sub x y) = x := by ext; simp [add,sub]
  have z := Proof.norm_add_le y (sub x y)
  rw [h] at z
  exact z

lemma norm_rev (x y : Vec n) : norm y ≤ norm x + norm (sub x y) := by
  have h : sub x (sub x y) = y := by ext; simp [sub]
  have z := Proof.norm_sub_le x (sub x y)
  rw [h] at z
  exact z

lemma adjoint_op {a : ℝ} (B : Rect m n) (bound : ∀ x, norm (B *ᵥ x) ≤ a*norm x)
    (y : Vec m) (ha : 0 ≤ a) : norm (Bᵀ *ᵥ y) ≤ a*norm y := by
  let x := Bᵀ *ᵥ y
  by_cases hz : x = 0
  · change norm x ≤ _
    rw [(norm_eq_zero_iff _).mpr hz]
    exact mul_nonneg ha (Proof.norm_nonneg _)
  have e : norm x^2 = dot y (B *ᵥ x) := by
    rw [norm_sq,sq_dot]
    change x ⬝ᵥ x = y ⬝ᵥ (B *ᵥ x)
    conv_rhs => rw [dotProduct_mulVec,← mulVec_transpose]
  have h := (le_abs_self _).trans ((abs_dot_le y (B *ᵥ x)).trans
    (mul_le_mul_of_nonneg_left (bound x) (Proof.norm_nonneg _)))
  apply le_of_mul_le_mul_right _ (norm_pos_of_ne_zero hz)
  change norm x * norm x ≤ _
  linarith only [e,h]

/-- Sketch and QR backward errors on all test vectors. B is the computed
sketch. s₀ is an upper singular value bound and s₀/κ a lower bound. -/
structure Sketch (A : Rect m n) (R : Mat n) (S : Rect d m) (B Q : Rect d n)
    (s₀ κ u bS q : ℝ) : Prop where
  scale : 0 < s₀
  cond : 1 ≤ κ
  upper : ∀ x, norm (A *ᵥ x) ≤ s₀*norm x
  lower : ∀ x, s₀*norm x ≤ κ*norm (A *ᵥ x)
  distortion : ∀ x, norm (A *ᵥ x)/10 ≤ norm (S *ᵥ A *ᵥ x) ∧
    norm (S *ᵥ A *ᵥ x) ≤ 19/10*norm (A *ᵥ x)
  isometry : ∀ y, norm (Q *ᵥ y) = norm y
  sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ bS*u*s₀*norm x
  qr : ∀ L : ℝ, (∀ x, norm (B *ᵥ x) ≤ L*norm x) →
    ∀ x, norm (sub (Q *ᵥ R *ᵥ x) (B *ᵥ x)) ≤ q*u*L*norm x
  bs : 0 ≤ bS
  bq : 0 ≤ q

structure Geometry (A : Rect m n) (R : Mat n) (s₀ κ : ℝ) : Prop where
  scale : 0 < s₀
  cond : 1 ≤ κ
  upper : ∀ x, norm (A *ᵥ x) ≤ s₀*norm x
  lower : ∀ x, s₀*norm x ≤ κ*norm (A *ᵥ x)
  enclosure : ∀ x, 49/500*norm (A *ᵥ x) ≤ norm (R *ᵥ x) ∧
    norm (R *ᵥ x) ≤ 951/500*norm (A *ᵥ x)

lemma Sketch.geometry {S : Rect d m} {B Q : Rect d n} {bS q : ℝ}
    (K : Sketch A R S B Q s₀ κ u bS q) (hu : 0 < u) (hs : (bS+3*q)*(κ*u) ≤ 1/500) :
    Geometry A R s₀ κ := by
  have hc := K.cond
  have hq := K.bq
  have hb := K.bs
  have hs₀ := K.scale
  have h1 : bS*u ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hc (mul_nonneg hb hu.le),
      mul_nonneg hq (mul_nonneg (show 0 ≤ κ by linarith) hu.le)]
  have hB : ∀ x, norm (B *ᵥ x) ≤ 3*s₀*norm x := by
    intro x
    linarith only [norm_diff (B *ᵥ x) (S *ᵥ A *ᵥ x),K.sketch x,(K.distortion x).2,
      K.upper x,mul_le_mul_of_nonneg_right h1 (mul_nonneg hs₀.le (Proof.norm_nonneg x)),
      mul_nonneg hs₀.le (Proof.norm_nonneg x)]
  refine ⟨K.scale,hc,K.upper,K.lower,?_⟩
  intro x
  have hqr := K.qr _ hB x
  have h2 := mul_le_mul_of_nonneg_left (K.lower x) (show 0 ≤ (bS+3*q)*u by positivity)
  have h3 := mul_le_mul_of_nonneg_right hs (Proof.norm_nonneg (A *ᵥ x))
  have p := norm_diff (Q *ᵥ R *ᵥ x) (B *ᵥ x)
  have r := norm_rev (Q *ᵥ R *ᵥ x) (B *ᵥ x)
  rw [K.isometry] at p r
  constructor <;> linarith only [p,r,hqr,h2,h3,K.sketch x,(K.distortion x).1,
    (K.distortion x).2,norm_rev (B *ᵥ x) (S *ᵥ A *ᵥ x),norm_diff (B *ᵥ x) (S *ᵥ A *ᵥ x)]

namespace Geometry
variable (G : Geometry A R s₀ κ)
include G
lemma invertible : IsUnit R.det := by
  apply (Matrix.isUnit_iff_isUnit_det R).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y he
  have h : R *ᵥ (x-y) = 0 := by rw [mulVec_sub,he,sub_self]
  have hl := (G.enclosure (x-y)).1
  rw [h,(norm_eq_zero_iff _).mpr rfl] at hl
  have hA : norm (A *ᵥ (x-y)) = 0 := by linarith [Proof.norm_nonneg (A *ᵥ (x-y))]
  have h₀ := G.lower (x-y)
  rw [hA,mul_zero] at h₀
  apply sub_eq_zero.mp
  apply (norm_eq_zero_iff _).mp
  exact le_antisymm (nonpos_of_mul_nonpos_right h₀ G.scale) (Proof.norm_nonneg _)

lemma bounds (x : Vec n) :
    49/500*norm (pre A R *ᵥ x) ≤ norm x ∧ norm x ≤ 951/500*norm (pre A R *ᵥ x) := by
  have h := G.enclosure (R⁻¹ *ᵥ x)
  rw [mulVec_mulVec x R,Matrix.mul_nonsing_inv R G.invertible,one_mulVec,mulVec_mulVec] at h
  exact h

lemma pre_op (x : Vec n) : norm (pre A R *ᵥ x) ≤ 11*norm x := by
  linarith only [(G.bounds x).1,Proof.norm_nonneg x]
lemma preT_op (x : Vec m) : norm ((pre A R)ᵀ *ᵥ x) ≤ 11*norm x :=
  adjoint_op _ G.pre_op _ (by norm_num)
lemma inv_op (x : Vec n) : s₀*norm (R⁻¹ *ᵥ x) ≤ 11*κ*norm x := by
  have h := G.lower (R⁻¹ *ᵥ x)
  rw [mulVec_mulVec] at h
  change _ ≤ κ*norm (pre A R *ᵥ x) at h
  linarith only [h,mul_le_mul_of_nonneg_left (G.pre_op x) (show 0 ≤ κ by linarith [G.cond])]
lemma invT_op (x : Vec n) : s₀*norm (R⁻¹ᵀ *ᵥ x) ≤ 11*κ*norm x := by
  have hp := G.scale
  have hk := G.cond
  have h : ∀ z, norm (R⁻¹ *ᵥ z) ≤ 11*κ/s₀*norm z := by
    intro z
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
    exact G.inv_op z
  have h' := adjoint_op _ h x (by
    have : 0 < κ := by linarith
    positivity)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm] at h'
  exact h'

lemma spectrum : hasSpectralBounds (normal A R) (1/4) 105 := by
  let Z := pre A R
  refine ⟨by norm_num,by norm_num,?_,?_⟩
  · intro i j
    have e : (Zᵀ*Z)ᵀ = Zᵀ*Z := by rw [transpose_mul,transpose_transpose]
    exact congrArg (fun B : Mat n => B j i) e
  · intro x
    have he : dot x (matVec (normal A R) x) = normSq (Z *ᵥ x) := by
      change x ⬝ᵥ ((Zᵀ * Z) *ᵥ x) = _
      rw [← mulVec_mulVec,dotProduct_mulVec,vecMul_transpose,sq_dot]
    rw [he,← norm_sq,← norm_sq]
    obtain ⟨hl,hu⟩ := G.bounds x
    change 49/500*norm (Z *ᵥ x) ≤ _ at hl
    change _ ≤ 951/500*norm (Z *ᵥ x) at hu
    have hn := Proof.norm_nonneg (Z *ᵥ x)
    constructor
    · linarith only [pow_le_pow_left₀ (Proof.norm_nonneg x) hu 2,sq_nonneg (norm (Z *ᵥ x))]
    · linarith only [pow_le_pow_left₀ (by positivity) hl 2,sq_nonneg (norm x)]
end Geometry
end IE43.Cutoff
