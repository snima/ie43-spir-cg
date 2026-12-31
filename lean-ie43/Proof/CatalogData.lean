/- Authors: Nima Sahraneshinsamani -/
import Proof.Householder

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

variable {B C : Rect d n} {R : Mat n} {L s₀ κ b : ℝ} {S : Rect d m} {A : Rect m n}

lemma accumulated (H : RoundSize d u g) {k : ℕ} (st : Stages u B k C)
    (hL : 0 ≤ L) (hb : ∀ x, norm (B *ᵥ x) ≤ L*norm x)
    (hs : 2*k*(100*n*d*u) ≤ 1) (z : Vec n) :
    |norm (C *ᵥ z)-norm (B *ᵥ z)| ≤ 2*k*(100*n*d*u)*L*norm z := by
  have hu := H.hu
  induction st generalizing z with
  | start => simp
  | @step k C E prev one ih =>
    push_cast at hs ⊢
    have hh : 2*k*(100*n*d*u) ≤ 1 := by
      linarith only [hs,show 0 ≤ (n:ℝ)*d*u by positivity]
    have hc : ∀ x, norm (C *ᵥ x) ≤ 2*L*norm x := by
      intro x
      linarith only [(abs_le.mp (ih hh x)).2,hb x,
        mul_le_mul_of_nonneg_right hh (mul_nonneg hL (Proof.norm_nonneg x))]
    have h := ab (stage_bound H one (by positivity) hc z) (ih hh z)
    rw [sub_add_sub_cancel] at h
    linarith only [h]

def P (m n : ℕ) (b : ℝ) :=
  50000000*D m n + 2*m + 500*(b+600*(n:ℝ)^5)

structure Data (A : Rect m n) (S : Rect d m) (B : Rect d n) (s₀ κ u b : ℝ) : Prop where
  hn : 0 < n
  hm : n ≤ m
  hd : n ≤ d
  height : d ≤ n^3
  hu : 0 < u
  scale : 0 < s₀
  cond : 1 ≤ κ
  upper : ∀ x, norm (A *ᵥ x) ≤ s₀*norm x
  lower : ∀ x, s₀*norm x ≤ κ*norm (A *ᵥ x)
  distortion : ∀ x, norm (A *ᵥ x)/10 ≤ norm (S *ᵥ A *ᵥ x) ∧
    norm (S *ᵥ A *ᵥ x) ≤ 19/10*norm (A *ᵥ x)
  bs : 0 ≤ b
  sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b*u*s₀*norm x

structure Ready (m n d : ℕ) (u b κ : ℝ) : Prop where
  rows : (m:ℝ)*u ≤ 1/2
  budget : D m n*(κ*u) ≤ 1/50000000
  total : (b+600*(n:ℝ)^2*d)*(κ*u) ≤ 1/500
  round : RoundSize d u (2*d*u)
  loop : 2*n*(100*n*d*u) ≤ 1
  init : b*u ≤ 1

lemma ready (K : Data A S B s₀ κ u b) (hs : P m n b*(κ*u) ≤ 1) : Ready m n d u b κ := by
  have hu := K.hu
  have hκ : 0 < κ := by linarith only [K.cond]
  have hδ : u ≤ κ*u := by linarith only [mul_le_mul_of_nonneg_right K.cond hu.le]
  have hb := K.bs
  have hd : 0 ≤ D m n := by unfold D app; positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast K.hn
  have hnd : (1:ℝ) ≤ d := hn.trans (Nat.cast_le.mpr K.hd)
  have he : (d:ℝ) ≤ n^3 := by exact_mod_cast K.height
  have h5 : (n:ℝ)^2*d ≤ (n:ℝ)^5 := by
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (n:ℝ))]
  have hn2 : (1:ℝ) ≤ (n:ℝ)^2 := by nlinarith only [hn]
  have hl := mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg (α:=ℝ) d)
  unfold P at hs
  have ht : 50000000*D m n*(κ*u)+2*m*u+500*(b+600*(n:ℝ)^2*d)*(κ*u) ≤ 1 := by
    linarith only [hs,mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_right h5 (mul_nonneg hκ.le hu.le)]
  have h0 : 0 ≤ D m n*(κ*u) := by positivity
  have h1 : 0 ≤ (m:ℝ)*u := by positivity
  have h2 : 0 ≤ (b+600*(n:ℝ)^2*d)*(κ*u) := by positivity
  have h3 : (b+600*(n:ℝ)^2*d)*(κ*u) ≤ 1/500 := by linarith only [ht,h0,h1]
  have h4 : b*u+600*(n:ℝ)^2*d*u ≤ 1/500 := by
    linarith only [h3,mul_le_mul_of_nonneg_left hδ (show 0 ≤ b+600*(n:ℝ)^2*d by positivity)]
  have h6 : (n:ℝ)^2*d*u ≤ 1/300000 := by linarith only [h4,mul_nonneg hb hu.le]
  refine ⟨by linarith only [ht,h0,h2],by linarith only [ht,h1,h2],h3,
    ⟨hu,?_,?_,rfl⟩,by linarith only [h6],?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hnd hu.le,hu]
  · linarith only [mul_le_mul_of_nonneg_right hl hu.le,h6]
  · linarith only [h4,show 0 ≤ (n:ℝ)^2*d*u by positivity]

lemma geometry (K : Data A S B s₀ κ u b) (J : QR B R u) (h : Ready m n d u b κ) :
    Geometry A R s₀ κ := by
  obtain ⟨C,p,pad⟩ := J.steps
  have hb := K.bs
  have hu := K.hu
  have h0 := K.scale
  have hB : ∀ x, norm (B *ᵥ x) ≤ 3*s₀*norm x := by
    intro x
    linarith only [norm_diff (B *ᵥ x) (S *ᵥ A *ᵥ x),K.sketch x,(K.distortion x).2,
      K.upper x,mul_le_mul_of_nonneg_right h.init (mul_nonneg h0.le (Proof.norm_nonneg x)),
      mul_nonneg h0.le (Proof.norm_nonneg x)]
  refine ⟨K.scale,K.cond,K.upper,K.lower,?_⟩
  intro x
  have e := accumulated h.round p (by positivity) hB h.loop x
  rw [pad.norm_eq x] at e
  have h2 := mul_le_mul_of_nonneg_left (K.lower x) (show 0 ≤ (b+600*(n:ℝ)^2*d)*u by positivity)
  have h3 := mul_le_mul_of_nonneg_right h.total (Proof.norm_nonneg (A *ᵥ x))
  constructor <;> linarith only [(abs_le.mp e).1,(abs_le.mp e).2,h2,h3,K.sketch x,
    (K.distortion x).1,(K.distortion x).2,norm_rev (B *ᵥ x) (S *ᵥ A *ᵥ x),
    norm_diff (B *ᵥ x) (S *ᵥ A *ᵥ x)]

lemma diagonal (K : Data A S B s₀ κ u b) (J : QR B R u) (h : Ready m n d u b κ) :
    ∀ i, R i i ≠ 0 := by
  have he := (geometry K J h).invertible.ne_zero
  rw [Matrix.det_of_isUpperTriangular J.upper] at he
  exact fun i => (Finset.prod_ne_zero_iff.mp he) i (Finset.mem_univ _)

theorem example64 : P 64 64 0 * (1*(1/2^53)) ≤ 1 := by norm_num [P,D,app]

end IE43.Catalog
