/- Authors: Nima Sahraneshinsamani -/
import Proof.Geometry

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 2000000
variable {m n : ℕ} {A : Rect m n} {R : Mat n} {s₀ κ u a b : ℝ}

def app (m n : ℕ) : ℝ := 31284*(n:ℝ)^2 + 264*m*n

/-- Kernel backward errors for the two solves and two matvecs. -/
structure Four (A : Rect m n) (R : Mat n) (s₀ u a b : ℝ)
    (p x : Vec n) (y : Vec m) (z w : Vec n) : Prop where
  solve : norm (sub (R *ᵥ x) p) ≤ 2*a*u*s₀*norm x
  forward : norm (sub y (A *ᵥ x)) ≤ a*u*s₀*norm x
  transpose : norm (sub z (Aᵀ *ᵥ y)) ≤ b*u*s₀*norm y
  back : norm (sub (Rᵀ *ᵥ w) z) ≤ 2*a*u*s₀*norm w

lemma triangle (x y z : Vec n) : norm (sub x z) ≤ norm (sub x y)+norm (sub y z) := by
  have h : add (sub x y) (sub y z) = sub x z := by ext; simp [add,sub]
  have e := Proof.norm_add_le (sub x y) (sub y z)
  rw [h] at e
  exact e

lemma lift_error {B : Rect m n} {K : ℝ} (h : ∀ x, norm (B *ᵥ x) ≤ K*norm x)
    (x y : Vec n) : norm (sub (B *ᵥ x) (B *ᵥ y)) ≤ K*norm (sub x y) := by
  have e := h (x-y)
  rw [mulVec_sub] at e
  exact e

lemma first_pair {p x z w : Vec n} {y : Vec m} (G : Geometry A R s₀ κ)
    (F : Four A R s₀ u a b p x y z w) (hu : 0 < u) (ha : 0 ≤ a)
    (smallA : 506*(a*(κ*u)) ≤ 1) :
    norm (sub y (pre A R *ᵥ p)) ≤ 506*(a*(κ*u))*norm p ∧ norm y ≤ 12*norm p := by
  have hp := Proof.norm_nonneg p
  have hk : 0 < κ := by linarith [G.cond]
  have h0 := G.scale
  have hx : s₀*norm x ≤ 22*κ*norm p := by
    have h := G.inv_op (R *ᵥ x)
    rw [mulVec_mulVec,Matrix.nonsing_inv_mul R G.invertible,one_mulVec] at h
    have hr := (norm_diff (R *ᵥ x) p).trans (add_le_add le_rfl F.solve)
    have hsmall : 22*(a*(κ*u)) ≤ 1/2 := by linarith only [smallA]
    linarith only [h,mul_le_mul_of_nonneg_left hr (show 0 ≤ 11*κ by positivity),
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg h0.le (Proof.norm_nonneg x))]
  have e := lift_error G.pre_op (R *ᵥ x) p
  have hid : pre A R *ᵥ R *ᵥ x = A *ᵥ x := by
    rw [pre,mulVec_mulVec,Matrix.mul_assoc,Matrix.nonsing_inv_mul R G.invertible,Matrix.mul_one]
  rw [hid] at e
  have hxy : norm (sub y (pre A R *ᵥ p)) ≤ 506*(a*(κ*u))*norm p := by
    linarith only [triangle y (A *ᵥ x) (pre A R *ᵥ p),e,F.solve,F.forward,
      mul_le_mul_of_nonneg_left hx (show 0 ≤ a*u by positivity)]
  exact ⟨hxy,by linarith only [hxy,norm_diff y (pre A R *ᵥ p),G.pre_op p,
    mul_le_mul_of_nonneg_right smallA hp]⟩

lemma last_pair {p x z w : Vec n} {y : Vec m} (G : Geometry A R s₀ κ)
    (F : Four A R s₀ u a b p x y z w) :
    norm (sub w ((pre A R)ᵀ *ᵥ y)) ≤
      22*(a*(κ*u))*norm w+11*(b*(κ*u))*norm y := by
  have hk : 0 < κ := by linarith [G.cond]
  have hs := G.scale
  have e : norm (sub (Rᵀ *ᵥ w) (Aᵀ *ᵥ y)) ≤ 2*a*u*s₀*norm w + b*u*s₀*norm y :=
    (triangle _ z _).trans (add_le_add F.back F.transpose)
  have h := G.invT_op ((Rᵀ *ᵥ w) - (Aᵀ *ᵥ y))
  rw [mulVec_sub,mulVec_mulVec,← transpose_mul,Matrix.mul_nonsing_inv R G.invertible,
    transpose_one,one_mulVec,mulVec_mulVec,← transpose_mul] at h
  change s₀*norm (sub w ((pre A R)ᵀ *ᵥ y)) ≤ 11*κ*norm (sub (Rᵀ *ᵥ w) (Aᵀ *ᵥ y)) at h
  apply le_of_mul_le_mul_left _ hs
  linarith only [h,mul_le_mul_of_nonneg_left e (show 0 ≤ 11*κ by positivity)]

lemma four_error {p x z w : Vec n} {y : Vec m} (G : Geometry A R s₀ κ)
    (F : Four A R s₀ u a b p x y z w) (hu : 0 < u) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : (15642*a+132*b)*(κ*u) ≤ 1) :
    norm (sub w (matVec (normal A R) p)) ≤ (15642*a+132*b)*(κ*u)*norm p := by
  have hk : 0 < κ := by linarith [G.cond]
  have h₁ : 0 ≤ a*(κ*u) := by positivity
  have h₂ : 0 ≤ b*(κ*u) := by positivity
  obtain ⟨hxy,hy⟩ := first_pair G F hu ha (by linarith only [hs,h₁,h₂])
  have he := last_pair G F
  have hw : norm w ≤ 300*norm p := by
    have aw : 22*(a*(κ*u)) ≤ 1/2 := by linarith only [hs,h₁,h₂]
    have by' : 11*(b*(κ*u)) ≤ 1 := by linarith only [hs,h₁,h₂]
    linarith only [he,norm_diff w ((pre A R)ᵀ *ᵥ y),G.preT_op y,hy,Proof.norm_nonneg p,
      mul_le_mul_of_nonneg_right aw (Proof.norm_nonneg w),
      mul_le_mul_of_nonneg_right by' (Proof.norm_nonneg y)]
  change norm (sub w (((pre A R)ᵀ * pre A R) *ᵥ p)) ≤ _
  rw [← mulVec_mulVec]
  apply (triangle _ ((pre A R)ᵀ *ᵥ y) _).trans
  have ht := lift_error G.preT_op y (pre A R *ᵥ p)
  linarith only [ht,hxy,he,mul_le_mul_of_nonneg_left hw h₁,
    mul_le_mul_of_nonneg_left hy h₂,mul_nonneg h₁ (Proof.norm_nonneg p)]

def Implements (A : Rect m n) (R : Mat n) (s₀ u : ℝ) (op : ℕ → Vec n → Vec n) :=
  ∀ i p, ∃ x y z, Four A R s₀ u (2*(n:ℝ)^2) (2*m*(n:ℝ)) p x y z (op i p)

lemma application {op : ℕ → Vec n → Vec n} (G : Geometry A R s₀ κ)
    (F : Implements A R s₀ u op) (hu : 0 < u) (hs : app m n*(κ*u) ≤ 1) (i : ℕ) (p : Vec n) :
    norm (sub (op i p) (matVec (normal A R) p)) ≤ app m n*(κ*u)*norm p := by
  have e : app m n = 15642*(2*(n:ℝ)^2)+132*(2*m*(n:ℝ)) := by unfold app; ring
  obtain ⟨x,y,z,h⟩ := F i p
  rw [e] at hs ⊢
  exact four_error G h hu (by positivity) (by positivity) hs

end IE43.Cutoff
