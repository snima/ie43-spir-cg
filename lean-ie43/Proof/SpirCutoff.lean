/- Authors: Nima Sahraneshinsamani -/
import Proof.FourFactor

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 2000000
variable {m n d : ℕ} {A : Rect m n} {R : Mat n} {S : Rect d m} {B Q : Rect d n}
variable {s₀ κ u bS q P : ℝ}

def coeff (m n : ℕ) := app m n + 2*(n:ℝ)
def dotErr (n : ℕ) (u : ℝ) := 2*(n:ℝ)*u
def limit (m n : ℕ) (bS q P : ℝ) :=
  1+500*(bS+3*q)+2*(m:ℝ)+P+10^24*(height n:ℝ)^2*coeff m n
def forwardConstant (m n : ℕ) := 2*10^23*(height n:ℝ)^5*coeff m n+4

lemma threshold (hn : 0 < n) (K : Sketch A R S B Q s₀ κ u bS q) (hu : 0 < u)
    (hP : 1 ≤ P) (hs : κ*u ≤ 1/limit m n bS q P) :
    u ≤ 1 ∧ m*u ≤ 1/2 ∧ P*u ≤ 1 ∧ (bS+3*q)*(κ*u) ≤ 1/500 ∧
    app m n*(κ*u) ≤ 1 ∧ u ≤ dotErr n u ∧
    app m n*(κ*u)+dotErr n u ≤ coeff m n*(κ*u) ∧
    small n (app m n*(κ*u)) (dotErr n u) := by
  have hk := K.cond
  have hd : u ≤ κ*u := by linarith only [mul_le_mul_of_nonneg_right hk hu.le]
  have hδ := hu.trans_le hd
  have hb := K.bs
  have hq := K.bq
  have hP' : 0 ≤ P := by linarith
  have ha : 0 ≤ app m n := by unfold app; positivity
  have hc : 0 ≤ coeff m n := by unfold coeff; positivity
  have hp : 0 < limit m n bS q P := by unfold limit; positivity
  rw [le_div_iff₀ hp] at hs
  unfold limit at hs
  have hbase : 0 ≤ (bS+3*q)*(κ*u) := by positivity
  have h₁ : 0 ≤ (m:ℝ)*(κ*u) := by positivity
  have h₂ : 0 ≤ P*(κ*u) := by positivity
  have h₃ : 0 ≤ (height n:ℝ)^2*coeff m n*(κ*u) := by positivity
  have h4 : (height n:ℝ)^2*coeff m n*(κ*u) ≤ 1/10^24 := by
    linarith only [hs,hbase,h₁,h₂,hδ]
  have h5 : coeff m n*(κ*u) ≤ 1/10^24 := by
    linarith only [h4,mul_le_mul_of_nonneg_right (one_le_pow₀ (height_one n) (n:=2))
      (mul_nonneg hc hδ.le)]
  have he : app m n*(κ*u)+dotErr n u ≤ coeff m n*(κ*u) := by
    unfold coeff dotErr
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) n)]
  have hγ : u ≤ dotErr n u := by
    have h : (1:ℝ) ≤ n := by exact_mod_cast hn
    unfold dotErr
    nlinarith
  refine ⟨?_,?_,?_,?_,?_,hγ,he,?_⟩
  · linarith only [hs,hbase,h₁,h₂,h₃,hd]
  · linarith only [hs,hbase,h₂,h₃,hδ,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) m)]
  · linarith only [hs,hbase,h₁,h₃,hδ,mul_le_mul_of_nonneg_left hd hP']
  · linarith only [hs,hδ,h₁,h₂,h₃]
  · linarith only [he,h5,hγ,hu]
  · unfold small
    linarith only [h4,mul_le_mul_of_nonneg_left he (sq_nonneg (height n:ℝ))]

/-- End-to-end forward error under the specified local kernel contracts, with
rounded input. No trace, spectral, logarithmic dimension or residual hypotheses. -/
theorem spir_cg (hn : 0 < n) (K : Sketch A R S B Q s₀ κ u bS q) (hu : 0 < u)
    (hP : 1 ≤ P) (hs : κ*u ≤ 1/limit m n bS q P)
    (F : Arithmetic n (dotErr n u) u) (op : ℕ → Vec n → Vec n)
    (four : Implements A R s₀ u op)
    (c c' : Vec n) (input : norm (sub c' c) ≤ u*norm c) :
    IsUnit R.det ∧ hasSpectralBounds (normal A R) (1/4) 105 ∧
    F.index op c' ≤ logSteps u ∧ F.index op c' ≤ 30*n ∧
    (∀ i < F.index op c', F.den op i (F.run op c' i).p ≠ 0 ∧ F.rr i (F.run op c' i).r ≠ 0) ∧
    ∃ y : Vec n, matVec (normal A R) y = c ∧
      norm (sub (F.answer op c') y) ≤ forwardConstant m n*(κ*u)*norm c := by
  obtain ⟨hu1,_,_,hsk,ha,hγ,hτ,hsmall⟩ := threshold hn K hu hP hs
  have G := K.geometry hu hsk
  have spec := G.spectrum
  have hk : 0 < κ := by linarith [K.cond]
  have happ : 0 ≤ app m n*(κ*u) := by unfold app; positivity
  let y := Minv spec.2.2.1 c
  let y' := Minv spec.2.2.1 c'
  have hy : matVec (normal A R) y = c := matVec_Minv spec c
  have hy' : matVec (normal A R) y' = c' := matVec_Minv spec c'
  obtain ⟨hlog,hd,hguards,herr⟩ :=
    F.solve op hn spec happ hu hγ hsmall (application G four hu ha) c' y' hy'
  refine ⟨G.invertible,spec,hlog,hd,hguards,y,hy,?_⟩
  have hc := Proof.norm_nonneg c
  have hc' : norm c' ≤ 2*norm c := by
    linarith only [norm_diff c' c,input,mul_le_mul_of_nonneg_right hu1 hc]
  have he : norm (sub y' y) ≤ 4*(κ*u)*norm c := by
    have h := norm_Minv_le spec (matVec (normal A R) (sub y' y))
    rw [Minv_matVec spec,matVec_sub,hy',hy] at h
    linarith only [h,input,mul_le_mul_of_nonneg_right K.cond (mul_nonneg hu.le hc)]
  apply (triangle _ y' _).trans
  have hp : 0 ≤ 10^23*(height n:ℝ)^5 := by positivity
  have hC : 0 ≤ coeff m n*(κ*u) := by unfold coeff app; positivity
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hτ hp) hc' (Proof.norm_nonneg _) (mul_nonneg hp hC)
  unfold forwardConstant
  linarith only [he,herr,h₁]
end IE43.Cutoff
