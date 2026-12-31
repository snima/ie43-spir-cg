/- Authors: Nima Sahraneshinsamani -/
import Proof.Reflector

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

def Pivot (u : ℝ) (v X Y : Vec d) : Prop :=
  ∃ (f x y : Vec d) (D : DotNoise u) (δ : ℝ),
    X = add f x ∧ Y = add f y ∧ dot f x = 0 ∧ dot v f = 0 ∧ x ≠ 0 ∧ dot x y ≤ 0 ∧
    |δ| ≤ u ∧ norm y = Real.sqrt (roundedDot D x x)*(1+δ) ∧
    ∀ i, |v i - (x i - y i)| ≤ u * |x i - y i|

lemma squareSub (x y : Vec d) : norm (sub x y)^2 = norm x^2 + norm y^2 - 2*dot x y := by
  simp only [norm_sq,← dot_self,dot_sub_left,dot_sub_right,dot_comm y x]
  ring

lemma pivotB {X Y : Vec d} (H : RoundSize d u g) (p : Pivot u v X Y) :
    0 < norm v ∧ norm (sub Y (reflectV v X)) ≤ 50*g*norm X := by
  obtain ⟨f,x,y,D,δ,rfl,rfl,hf,hv,hx,hxy,hd,hy,hv'⟩ := p
  have hg := H.hu.trans_le H.ug
  have sx := norm_pos_of_ne_zero hx
  obtain ⟨hdiff,hy'⟩ := lengthB H D hd hy
  have hX : norm x ≤ norm (add f x) := by
    apply le_of_sq_le_sq _ (Proof.norm_nonneg _)
    simp only [norm_sq,← dot_self,dot_add_left,dot_add_right,dot_comm x f,hf]
    linarith only [show 0 ≤ dot f f by rw [dot_self]; exact normSq_nonneg _]
  let e := sub v (sub x y)
  have he : norm e ≤ 3*g*norm x := by
    have hh : norm e ≤ u*norm (sub x y) := component_bound H.hu.le hv'
    exact hh.trans ((mul_le_mul H.ug ((Proof.norm_sub_le x y).trans
      (show norm x+norm y ≤ 3*norm x by linarith only [hy'])) (Proof.norm_nonneg _) hg.le).trans (by ring_nf; exact le_rfl))
  have hvx : norm x/2 ≤ norm v := by
    have hl : norm x ≤ norm (sub x y) := by
      apply le_of_sq_le_sq _ (Proof.norm_nonneg _)
      linarith only [squareSub x y,hxy,sq_nonneg (norm y)]
    have hh : norm (sub x y) ≤ norm v + norm e := norm_rev v _
    linarith only [hl,hh,he,mul_le_mul_of_nonneg_right H.small sx.le,sx]
  have hp : 0 < norm v := by linarith only [sx,hvx]
  have hsmall : norm e ≤ norm x := by
    linarith only [he,mul_le_mul_of_nonneg_right H.small sx.le,sx]
  have hid : norm v^2-2*dot v (add f x) =
      (norm y^2-norm x^2) - 2*dot e y + norm e^2 := by
    have h : sub x v = sub y e := by ext; simp [e,sub]; ring
    rw [dot_add_right,hv,dot_comm v x]
    linarith only [squareSub x v,squareSub y e,congrArg (fun z => norm z^2) h,dot_comm e y]
  have hval : |norm v^2-2*dot v (add f x)| ≤ 21*g*norm x^2 := by
    rw [hid]
    rw [abs_sub_comm] at hdiff
    have h₁ := db he hy'
    have h₂ := mul_le_mul he hsmall (Proof.norm_nonneg e) (by positivity)
    have h₃ : |norm e^2| ≤ 3*g*norm x*norm x := by rw [abs_of_nonneg (sq_nonneg _),sq]; exact h₂
    have hl := ab (sb hdiff (mb (show |(2:ℝ)| ≤ 2 by norm_num) h₁)) h₃
    linarith only [hl]
  have hc : norm (sub (sub (add f x) v) (reflectV v (add f x))) ≤ 42*g*norm x := by
    apply le_of_mul_le_mul_right _ hp
    have h := diff_reflect hp (add f x) 1
    rw [one_mul,show smul 1 v = v by ext; simp [smul]] at h
    linarith only [h,hval,mul_le_mul_of_nonneg_left hvx (mul_nonneg hg.le sx.le)]
  refine ⟨hp,?_⟩
  apply (triangle _ (sub (add f x) v) _).trans
  rw [show sub (add f y) (sub (add f x) v) = e by ext; simp [e,sub,add]; ring]
  linarith only [hc,he,mul_le_mul_of_nonneg_left hX hg.le,mul_nonneg hg.le sx.le]

end IE43.Catalog
