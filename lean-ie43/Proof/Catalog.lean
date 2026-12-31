/- Authors: Nima Sahraneshinsamani -/
import Proof.CatalogData

import Proof.RowArithmetic

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

variable {A : Rect m n} {S : Rect d m} {B : Rect d n} {R : Mat n} {s₀ κ b : ℝ}

/-- The only smallness test is the polynomial interpretation of section 6.
QR and both solves are specified by arithmetic operations. This form keeps the
two-case error bound `fullPrice`; `ie43` below replaces it by one polynomial. -/
theorem ie43_price (K : Data A S B s₀ κ u b) (J : QR B R u)
    (small : P m n b*(κ*u) ≤ 1) (L : Rounding n u)
    (op : ℕ → Vec n → Vec n) (run : Operations A R u op)
    (c c' : Vec n) (input : ∀ i, |c' i-c i| ≤ u * |c i|) :
    let F := alg K.hn K.hm K.hu (ready K small).rows L
    IsUnit R.det ∧ (∀ i, R i i ≠ 0) ∧ hasSpectralBounds (normal A R) (1/4) 105 ∧
    ∃ k y, Stopped F op c' (app m n*(κ*u)) k ∧ k ≤ logSteps u ∧ k ≤ 200000*n ∧
      Safe F op c' k ∧ matVec (normal A R) y = c ∧
      norm (sub (F.run op c' k).x y) ≤ fullPrice m n κ u*norm c := by
  have hn := K.hn
  have hm := K.hm
  have hu := K.hu
  have h := ready K small
  have hs := h.rows
  have hd := h.budget
  let F := alg hn hm hu hs L
  have G := geometry K J h
  have spec := G.spectrum
  obtain ⟨h1,hnu,hg⟩ := precision hn hm hu hs
  have hdg := diagonal K J h
  have hu' : u ≤ 1/2 := by
    have e : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hnu,mul_le_mul_of_nonneg_right e hu.le]
  have kernels : FourKernels A R u op := by
    intro i p
    obtain ⟨x,D,E,hx,hw⟩ := run i p
    exact ⟨x,D,E,hx.backward hdg hu hu' hnu,hw.backward (fun j => hdg j) hu hu' hnu⟩
  have hκ : 0 < κ := by linarith only [K.cond]
  have hε : 0 ≤ app m n*(κ*u) := by unfold app; positivity
  have hl := (effective m n K.cond hu).trans hd
  have ha : app m n*(κ*u) ≤ 1 := by unfold noise at hl; linarith
  have H : Model (normal A R) (app m n*(κ*u)) (dotErr n u) u := ⟨spec,hε,hu,hg,hl⟩
  let y := Minv spec.2.2.1 c
  let y' := Minv spec.2.2.1 c'
  have hy : matVec (normal A R) y = c := matVec_Minv spec c
  have hy' : matVec (normal A R) y' = c' := matVec_Minv spec c'
  obtain ⟨k,st,kl,kd,gd,err⟩ := solve hn H F op
    (application G (kernel_contract kernels G hu hnu hs) hu ha) c' y' hy'
  refine ⟨G.invertible,hdg,spec,k,y,st,kl,kd,gd,hy,?_⟩
  have hi : norm (sub c' c) ≤ u*norm c := component_bound hu.le input
  have hc : norm c' ≤ 2*norm c := by
    linarith only [norm_diff c' c,hi,mul_le_mul_of_nonneg_right h1 (Proof.norm_nonneg c)]
  have he : norm (sub y' y) ≤ 4*u*norm c := by
    have h := norm_Minv_le spec (matVec (normal A R) (sub y' y))
    rw [Minv_matVec spec,matVec_sub,hy',hy] at h
    linarith only [h,hi]
  apply (triangle _ y' _).trans
  unfold fullPrice
  linarith only [he,err,mul_le_mul_of_nonneg_left hc (price_nn n hε hu hg)]

theorem ie43 (K : Data A S B s₀ κ u b) (J : QR B R u)
    (small : P m n b*(κ*u) ≤ 1) (L : Rounding n u)
    (op : ℕ → Vec n → Vec n) (run : Operations A R u op)
    (c c' : Vec n) (input : ∀ i, |c' i-c i| ≤ u * |c i|) :
    let F := alg K.hn K.hm K.hu (ready K small).rows L
    IsUnit R.det ∧ (∀ i, R i i ≠ 0) ∧ hasSpectralBounds (normal A R) (1/4) 105 ∧
    ∃ k y, Stopped F op c' (app m n*(κ*u)) k ∧ k ≤ logSteps u ∧ k ≤ 200000*n ∧
      Safe F op c' k ∧ matVec (normal A R) y = c ∧
      norm (sub (F.run op c' k).x y) ≤ poly m n*(κ*u)*norm c := by
  obtain ⟨a,b,d,k,y,e,f,g,h,i,j⟩ := ie43_price K J small L op run c c' input
  exact ⟨a,b,d,k,y,e,f,g,h,i,j.trans
    (mul_le_mul_of_nonneg_right (polynomial_price m n K.cond K.hu) (Proof.norm_nonneg c))⟩

end IE43.Catalog
