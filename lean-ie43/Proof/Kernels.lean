/- Authors: Nima Sahraneshinsamani -/
import Proof.RoundedDot

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 1500000
variable {n m d : ℕ} {u a : ℝ}

lemma fro_bound (A : Rect m n) (_ha : 0 ≤ a) (h : ∀ x, norm (A *ᵥ x) ≤ a*norm x) :
    (∑ i, normSq (A i)) ≤ ((n:ℝ)*a)^2 ∧ (∑ i, normSq (Aᵀ i)) ≤ ((n:ℝ)*a)^2 := by
  have e : (∑ i, normSq (A i)) = ∑ i, normSq (Aᵀ i) := by
    unfold normSq
    rw [Finset.sum_comm]; rfl
  rw [e,and_self]
  calc
    _ ≤ ∑ _ : Fin n, a^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hx : norm (Pi.single i (1:ℝ) : Vec n) = 1 := by
        simp [norm,normSq,Pi.single_apply,ite_pow]
      have he : A *ᵥ Pi.single i 1 = Aᵀ i := by
        ext j
        change (A j) ⬝ᵥ Pi.single i 1 = _
        rw [dotProduct_single,mul_one]; rfl
      have hb := h (Pi.single i 1)
      rw [he,hx,mul_one] at hb
      rw [← norm_sq]
      exact pow_le_pow_left₀ (Proof.norm_nonneg _) hb 2
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show n ≤ n^2 by nlinarith)) (sq_nonneg _)

lemma combine_rows (A : Rect m n) {e : Vec m} {K : ℝ} (ha : 0 ≤ a) (hk : 0 ≤ K)
    (hf : ∑ i, normSq (A i) ≤ a^2) (he : ∀ i, |e i| ≤ K*norm (A i)) :
    norm e ≤ K*a := by
  apply le_of_sq_le_sq _ (mul_nonneg hk ha)
  rw [norm_sq,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left hf (sq_nonneg K))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (he i) 2
  simpa only [sq_abs,mul_pow,norm_sq] using h

/-- Componentwise substitution backward error. -/
def Substitution (R : Mat n) (p x : Vec n) (u : ℝ) :=
  ∃ E : Mat n, (R+E) *ᵥ x = p ∧ ∀ i j, |E i j| ≤ dotErr n u * |R i j|

lemma solve_error {R : Mat n} {p x : Vec n} (hu : 0 < u) (ha : 0 ≤ a)
    (hf : ∑ i, normSq (R i) ≤ a^2) (h : Substitution R p x u) :
    norm (sub (R *ᵥ x) p) ≤ (dotErr n u*norm x)*a := by
  obtain ⟨E,hp,he⟩ := h
  have hn : 0 ≤ dotErr n u := by unfold dotErr; positivity
  apply combine_rows R ha (mul_nonneg hn (Proof.norm_nonneg _)) hf
  intro i
  have hd : sub (R *ᵥ x) p i = -dot (E i) x := by
    rw [← hp,add_mulVec]
    change (R *ᵥ x) i - ((R *ᵥ x) i + dot (E i) x) = _
    ring
  rw [hd,abs_neg]
  apply (abs_dot_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (component_bound hn (he i)) (Proof.norm_nonneg x)).trans
  exact le_of_eq (by ring)

def roundedMV (A : Rect m n) (x : Vec n) (D : Fin m → DotNoise u) : Vec m :=
  fun i => roundedDot (D i) (A i) x

lemma mv_error (A : Rect m n) (x : Vec n) (D : Fin m → DotNoise u)
    (hu : 0 < u) (hn : n*u ≤ 1/2) (ha : 0 ≤ a) (hf : ∑ i, normSq (A i) ≤ a^2) :
    norm (sub (roundedMV A x D) (A *ᵥ x)) ≤ (dotErr n u*norm x)*a := by
  have hg : 0 ≤ dotErr n u := by unfold dotErr; positivity
  apply combine_rows A ha (mul_nonneg hg (Proof.norm_nonneg _)) hf
  intro i
  exact (dot_error (D i) (A i) x hu hn).trans (le_of_eq (by ring))

/-- The order of the four kernels is part of the hypothesis. -/
def FourKernels (A : Rect m n) (R : Mat n) (u : ℝ) (op : ℕ → Vec n → Vec n) :=
  ∀ i p, ∃ (x : Vec n) (D : Fin m → DotNoise u) (E : Fin n → DotNoise u),
    Substitution R p x u ∧
    Substitution Rᵀ (roundedMV Aᵀ (roundedMV A x D) E) (op i p) u

variable {A : Rect m n} {R : Mat n} {s₀ κ : ℝ}
lemma kernel_contract {op : ℕ → Vec n → Vec n} (K : FourKernels A R u op)
    (G : Geometry A R s₀ κ) (hu : 0 < u) (hn : n*u ≤ 1/2) (hm : m*u ≤ 1/2) :
    Implements A R s₀ u op := by
  have hp := G.scale
  have hR : ∀ x, norm (R *ᵥ x) ≤ 2*s₀*norm x := by
    intro x
    linarith only [(G.enclosure x).2,G.upper x,mul_nonneg hp.le (Proof.norm_nonneg x)]
  obtain ⟨hr,hrt⟩ := fro_bound R (by positivity) hR
  obtain ⟨ha,hat⟩ := fro_bound A hp.le G.upper
  intro i p
  obtain ⟨x,D,E,hx,hw⟩ := K i p
  let y := roundedMV A x D
  let z := roundedMV Aᵀ y E
  refine ⟨x,y,z,?_⟩
  constructor
  · exact (solve_error hu (by positivity) hr hx).trans (le_of_eq (by unfold dotErr; ring))
  · exact (mv_error A x D hu hn (by positivity) ha).trans (le_of_eq (by unfold dotErr; ring))
  · exact (mv_error Aᵀ y E hu hm (by positivity) hat).trans (le_of_eq (by unfold dotErr; ring))
  · exact (solve_error hu (by positivity) hrt hw).trans (le_of_eq (by unfold dotErr; ring))

variable {S : Rect d m} {B Q : Rect d n} {bS q P : ℝ}

def algorithm (hn : 0 < n) (hm : n ≤ m) (K : Sketch A R S B Q s₀ κ u bS q)
    (hu : 0 < u) (hP : 1 ≤ P) (hs : κ*u ≤ 1/limit m n bS q P) (L : Rounding n u) :
    Arithmetic n (dotErr n u) u :=
  let ht := threshold hn K hu hP hs
  L.arithmetic hu ht.1 ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hu.le).trans ht.2.1)

/-- Dimension-uniform stopping theorem for ordinary rounded CG. The two
literature inputs are the Householder QR and substitution backward errors. -/
theorem ie43 (hn : 0 < n) (hm : n ≤ m) (K : Sketch A R S B Q s₀ κ u bS q)
    (hu : 0 < u) (hP : 1 ≤ P) (hs : κ*u ≤ 1/limit m n bS q P)
    (L : Rounding n u) (op : ℕ → Vec n → Vec n) (kernels : FourKernels A R u op)
    (c c' : Vec n) (input : ∀ i, |c' i-c i| ≤ u * |c i|) :
    let F := algorithm hn hm K hu hP hs L
    IsUnit R.det ∧ hasSpectralBounds (normal A R) (1/4) 105 ∧
    F.index op c' ≤ logSteps u ∧ F.index op c' ≤ 30*n ∧
    (∀ i < F.index op c', F.den op i (F.run op c' i).p ≠ 0 ∧ F.rr i (F.run op c' i).r ≠ 0) ∧
    ∃ y : Vec n, matVec (normal A R) y = c ∧
      norm (sub (F.answer op c') y) ≤ forwardConstant m n*(κ*u)*norm c := by
  have ht := threshold hn K hu hP hs
  have hnu : (n:ℝ)*u ≤ 1/2 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hu.le).trans ht.2.1
  have G := K.geometry hu ht.2.2.2.1
  exact spir_cg hn K hu hP hs (algorithm hn hm K hu hP hs L) op
    (kernel_contract kernels G hu hnu ht.2.1) c c' (component_bound hu.le input)

end IE43.Cutoff
