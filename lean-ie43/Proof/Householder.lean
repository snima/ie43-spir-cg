/- Authors: Nima Sahraneshinsamani -/
import Proof.ColumnArithmetic

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

variable {B C : Rect d n} {L : ℝ}

def reflMat (v : Vec d) : Mat d := 1 - Matrix.of fun i j => (2*v i/norm v^2)*v j

lemma reflect_mul (v X : Vec d) : reflMat v *ᵥ X = reflectV v X := by
  rw [reflMat,sub_mulVec,one_mulVec]
  ext i
  simp only [Pi.sub_apply,Matrix.mulVec,dotProduct,Matrix.of_apply,reflectV,sub,smul,dot,
    mul_assoc,← Finset.mul_sum]
  ring

lemma colOp (hL : 0 ≤ L) (hb : ∀ j, norm (Bᵀ j) ≤ L) (z : Vec n) :
    norm (B *ᵥ z) ≤ n*L*norm z := by
  rw [← transpose_transpose B]
  apply adjoint_op _ _ _ (by positivity)
  intro x
  have hx := Proof.norm_nonneg x
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq,normSq]
  calc
    _ ≤ ∑ _j : Fin n, (L*norm x)^2 := by
      apply Finset.sum_le_sum
      intro j _
      change dot (Bᵀ j) x ^ 2 ≤ _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (db (hb j) le_rfl) 2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]
      rw [mul_pow (n:ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ n^2 by nlinarith)) (sq_nonneg _)

lemma stage_bound (H : RoundSize d u g) (s : Stage u B C)
    (hL : 0 ≤ L) (hb : ∀ x, norm (B *ᵥ x) ≤ L*norm x) (z : Vec n) :
    |norm (C *ᵥ z)-norm (B *ᵥ z)| ≤ 100*n*d*u*L*norm z := by
  have hu := H.hu
  have hg := hu.trans_le H.ug
  have hz := Proof.norm_nonneg z
  by_cases h : C = B
  · rw [h,sub_self,abs_zero]; positivity
  obtain ⟨v,hv,he⟩ := columns H s h
  let E := C - reflMat v * B
  have hc : ∀ j, norm (Eᵀ j) ≤ 50*g*L := by
    intro j
    have huj : norm (Bᵀ j) ≤ L := by
      have heq : B *ᵥ Pi.single j 1 = Bᵀ j := by
        ext i
        change B i ⬝ᵥ Pi.single j 1 = _
        rw [dotProduct_single,mul_one]; rfl
      have e := hb (Pi.single j 1)
      rw [heq,show norm (Pi.single j (1:ℝ) : Vec n) = 1 by
        simp [norm,normSq,Pi.single_apply,ite_pow],mul_one] at e
      exact e
    have hd : Eᵀ j = sub (Cᵀ j) (reflMat v *ᵥ Bᵀ j) := by ext; rfl
    rw [hd,reflect_mul]
    exact (he j).trans (mul_le_mul_of_nonneg_left huj (by positivity))
  have hk := colOp (by positivity) hc z
  unfold E at hk
  rw [sub_mulVec,← mulVec_mulVec,reflect_mul] at hk
  change norm (sub (C *ᵥ z) (reflectV v (B *ᵥ z))) ≤ _ at hk
  rw [← H.dim] at hk
  rw [← iso hv (B *ᵥ z)]
  exact abs_sub_le_iff.mpr ⟨by linarith only [hk,norm_diff (C *ᵥ z) (reflectV v (B *ᵥ z))],
    by linarith only [hk,norm_rev (C *ᵥ z) (reflectV v (B *ᵥ z))]⟩

inductive Stages (u : ℝ) (B : Rect d n) : ℕ → Rect d n → Prop
  | start : Stages u B 0 B
  | step {k : ℕ} {C E : Rect d n} (prev : Stages u B k C) (one : Stage u C E) :
      Stages u B (k+1) E

def Pad (C : Rect d n) (R : Mat n) :=
  ∃ e : Fin n ↪ Fin d, (∀ i, C (e i) = R i) ∧ (∀ j, j ∉ Set.range e → C j = 0)

lemma Pad.norm_eq {R : Mat n} (p : Pad C R) (z : Vec n) : norm (C *ᵥ z) = norm (R *ᵥ z) := by
  classical
  obtain ⟨e,he,hz⟩ := p
  unfold norm normSq
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (by
    intro i _ hi
    have h : i ∉ Set.range e := by simpa [Set.mem_range] using hi
    simp [Matrix.mulVec,hz i h])]
  rw [Finset.sum_image e.injective.injOn]
  simp [Matrix.mulVec,he]

structure QR (B : Rect d n) (R : Mat n) (u : ℝ) : Prop where
  upper : R.IsUpperTriangular
  steps : ∃ C, Stages u B n C ∧ Pad C R

end IE43.Catalog
