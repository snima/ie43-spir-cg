/- Authors: Nima Sahraneshinsamani -/
import Proof.PivotArithmetic

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

def Update (u : ℝ) (v X Y : Vec d) : Prop :=
  ∃ (D E : DotNoise u) (δ : ℝ) (P : PairNoise d u), |δ| ≤ u ∧
    let a := 2*roundedDot D v X/roundedDot E v v*(1+δ)
    Y = add (sub X (smul a v)) (updateError P X (-a) v)

lemma trailingB {X Y : Vec d} (H : RoundSize d u g) (hp : 0 < norm v)
    (p : Update u v X Y) : norm (sub Y (reflectV v X)) ≤ 50*g*norm X := by
  obtain ⟨D,E,δ,P,hd,hy⟩ := p
  let z := roundedDot D v X
  let r := roundedDot E v v
  let a := 2*z/r*(1+δ)
  have hg := H.hu.trans_le H.ug
  have hx := Proof.norm_nonneg X
  have hδ := hd.trans H.ug
  obtain ⟨hr,lo,_⟩ := H.selfB E v
  have hpos : 0 < r := lt_of_lt_of_le (by positivity) lo
  have hz : |z-dot v X| ≤ g*norm v*norm X := H.dotB D v X
  have hz' : |z| ≤ 2*norm v*norm X := by
    have h := ab hz (abs_dot_le v X)
    rw [sub_add_cancel] at h
    linarith only [h,mul_le_mul_of_nonneg_right H.small (mul_nonneg hp.le hx),mul_nonneg hp.le hx]
  have hid : a*r = 2*z*(1+δ) := by unfold a; field_simp
  have ha : |a| *norm v ≤ 10*norm X := by
    have hk : |1+δ| ≤ 5/4 := by linarith [abs_add_le (1:ℝ) δ,abs_one (α:=ℝ),H.small]
    have h := mb (mb (show |(2:ℝ)| ≤ 2 by norm_num) hz') hk
    rw [← hid,abs_mul,abs_of_pos hpos] at h
    apply le_of_mul_le_mul_right _ hp
    change norm v^2/2 ≤ r at lo
    linarith only [h,mul_le_mul_of_nonneg_left lo (abs_nonneg a)]
  have he : norm (sub (sub X (smul a v)) (reflectV v X)) ≤ 16*g*norm X := by
    apply le_of_mul_le_mul_right _ hp
    rw [diff_reflect hp,show a*norm v^2-2*dot v X =
      (2*(z-dot v X)+2*z*δ)-a*(r-norm v^2) by linarith only [hid]]
    have h2 : |(2:ℝ)| ≤ 2 := by norm_num
    have hh := sb (ab (mb h2 hz) (mb (mb h2 hz') hδ)) (mb (le_refl |a|) hr)
    linarith only [hh,mul_le_mul_of_nonneg_right ha (mul_nonneg hg.le hp.le)]
  apply (triangle _ (sub X (smul a v)) _).trans
  have key : sub Y (sub X (smul a v)) = updateError P X (-a) v := by
    change Y = add (sub X (smul a v)) (updateError P X (-a) v) at hy
    rw [hy]; ext; simp [sub,add]
  rw [key]
  have h := update_bound P X (-a) v H.hu (by linarith [H.ug,H.small])
  rw [abs_neg] at h
  linarith only [h,he,mul_le_mul_of_nonneg_left ha H.hu.le,
    mul_le_mul_of_nonneg_right H.ug hx,mul_nonneg hg.le hx]

def Stage (u : ℝ) (B C : Rect d n) : Prop :=
  C = B ∨ ∃ v, (∃ i, Pivot u v (Bᵀ i) (Cᵀ i)) ∧ ∀ j,
    (Cᵀ j = Bᵀ j ∧ dot v (Bᵀ j) = 0) ∨ Pivot u v (Bᵀ j) (Cᵀ j) ∨ Update u v (Bᵀ j) (Cᵀ j)

lemma columns {B C : Rect d n} (H : RoundSize d u g) (s : Stage u B C) (hne : C ≠ B) :
    ∃ v, 0 < norm v ∧ ∀ j, norm (sub (Cᵀ j) (reflectV v (Bᵀ j))) ≤ 50*g*norm (Bᵀ j) := by
  obtain ⟨v,⟨i,p⟩,h⟩ := s.resolve_left hne
  have hp := (pivotB H p).1
  refine ⟨v,hp,?_⟩
  intro j
  rcases h j with ⟨hc,hd⟩|q|q
  · rw [hc,reflectV,hd]
    have hg := H.hu.trans_le H.ug
    have hx := Proof.norm_nonneg (Bᵀ j)
    simp only [mul_zero,zero_div,show smul 0 v = 0 by ext; simp [smul],
      show sub (Bᵀ j) 0 = Bᵀ j by ext; simp [sub],
      show sub (Bᵀ j) (Bᵀ j) = 0 by ext; simp [sub], (norm_eq_zero_iff _).mpr rfl]
    positivity
  · exact (pivotB H q).2
  · exact trailingB H hp q

end IE43.Catalog
