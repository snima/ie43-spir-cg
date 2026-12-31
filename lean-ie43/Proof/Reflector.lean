/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetUniform

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

def reflectV (v X : Vec d) := sub X (smul (2*dot v X / norm v ^ 2) v)

lemma iso (hv : 0 < norm v) (X : Vec d) : norm (reflectV v X) = norm X := by
  apply (sq_eq_sq₀ (Proof.norm_nonneg _) (Proof.norm_nonneg _)).mp
  rw [norm_sq,← dot_self,norm_sq X,← dot_self]
  unfold reflectV
  rw [dot_sub_left,dot_sub_right,dot_smul_left,dot_sub_right,dot_smul_right,
    dot_smul_right,dot_comm X v,dot_self v,← norm_sq v]
  field_simp
  ring

lemma diff_reflect (hv : 0 < norm v) (X : Vec d) (a : ℝ) :
    norm (sub (sub X (smul a v)) (reflectV v X))*norm v =
      |a*norm v^2-2*dot v X| := by
  have e : sub (sub X (smul a v)) (reflectV v X) =
      smul ((2*dot v X-a*norm v^2)/norm v^2) v := by
    ext i
    simp only [reflectV,sub,smul]
    field_simp
    ring
  rw [e,norm_smul,abs_div,abs_of_pos (sq_pos_of_pos hv),abs_sub_comm (2*dot v X)]
  field_simp

structure RoundSize (d : ℕ) (u g : ℝ) : Prop where
  hu : 0 < u
  ug : u ≤ g
  small : g ≤ 1/100
  dim : 2*d*u = g

lemma RoundSize.dotB (H : RoundSize d u g) (D : DotNoise u) (x y : Vec d) :
    |roundedDot D x y-dot x y| ≤ g*norm x*norm y := by
  rw [← H.dim]
  exact dot_error D x y H.hu (by linarith only [H.dim,H.small])

lemma RoundSize.selfB (H : RoundSize d u g) (D : DotNoise u) (x : Vec d) :
    |roundedDot D x x-norm x^2| ≤ g*norm x^2 ∧
    norm x^2/2 ≤ roundedDot D x x ∧ roundedDot D x x ≤ 2*norm x^2 := by
  have h := H.dotB D x x
  rw [dot_self,← norm_sq,mul_assoc,← sq] at h
  have h' := mul_le_mul_of_nonneg_right H.small (sq_nonneg (norm x))
  exact ⟨h,by linarith only [(abs_le.mp h).1,h',sq_nonneg (norm x)],
    by linarith only [(abs_le.mp h).2,h',sq_nonneg (norm x)]⟩

lemma lengthB (H : RoundSize d u g) (D : DotNoise u) {δ : ℝ} (hd : |δ| ≤ u)
    (hy : norm y = Real.sqrt (roundedDot D x x)*(1+δ)) :
    |norm x^2-norm y^2| ≤ 6*g*norm x^2 ∧ norm y ≤ 2*norm x := by
  obtain ⟨h,lo,hi⟩ := H.selfB D x
  have hg := H.hu.trans_le H.ug
  have h₁ := hd.trans H.ug
  have h₂ : |(1+δ)^2-1| ≤ 3*g := by
    rw [show (1+δ)^2-1 = δ*(2+δ) by ring,abs_mul,mul_comm 3 g]
    exact mul_le_mul h₁ (by linarith [abs_add_le (2:ℝ) δ, H.small, abs_of_pos (by norm_num : (0:ℝ)<2)])
      (abs_nonneg _) hg.le
  have hr : 0 ≤ roundedDot D x x := by linarith only [lo,sq_nonneg (norm x)]
  have he : |norm x^2-norm y^2| ≤ 6*g*norm x^2 := by
    rw [abs_sub_comm,hy,mul_pow,Real.sq_sqrt hr]
    have k := mb (le_of_eq (abs_of_nonneg hr)) h₂
    have hh := ab h k
    rw [show roundedDot D x x-norm x^2+roundedDot D x x*((1+δ)^2-1) =
      roundedDot D x x*(1+δ)^2-norm x^2 by ring] at hh
    have hz : roundedDot D x x ≤ 3/2*norm x^2 := by
      linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right H.small (sq_nonneg (norm x)),sq_nonneg (norm x)]
    linarith only [hh,mul_le_mul_of_nonneg_right hz hg.le,mul_nonneg hg.le (sq_nonneg (norm x))]
  refine ⟨he,le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Proof.norm_nonneg _))⟩
  linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_right H.small (sq_nonneg (norm x)),sq_nonneg (norm x)]

end IE43.Catalog
