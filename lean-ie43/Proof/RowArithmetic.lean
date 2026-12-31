/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetUniform

noncomputable section
namespace IE43.Catalog
open Proof Cutoff LinearBudget Matrix
set_option maxHeartbeats 3000000
variable {n m d : ℕ} {u g : ℝ} {x y v : Vec d}

inductive Row (a x : Vec n) (i : Fin n) (u : ℝ) : Finset (Fin n) → ℝ → Prop
  | finish (t δ : ℝ) (hd : |δ| ≤ u) (hx : x i = t / a i * (1+δ)) :
      Row a x i u {i} t
  | subtract {s : Finset (Fin n)} (j : Fin n) (hj : j ∉ s) (t δ η : ℝ)
      (hd : |δ| ≤ u) (he : |η| ≤ u)
      (tail : Row a x i u s ((t-a j*x j*(1+δ))*(1+η))) :
      Row a x i u (insert j s) t

def Tri (R : Mat n) (p x : Vec n) (u : ℝ) :=
  ∀ i, Row (R i) x i u Finset.univ (p i)

lemma undo {δ η k : ℝ} (hu : 0 < u) (he : |η| ≤ u) (hu' : u ≤ 1/2)
    (hk : (k+1)*u ≤ 1/2) (hd : |δ| ≤ 2*k*u) :
    |(δ-η)/(1+η)| ≤ 2*(k+1)*u := by
  have ha := (abs_le.mp he).1
  rw [abs_div,abs_of_pos (show 0 < 1+η by linarith),div_le_iff₀ (by linarith)]
  have hp : 0 ≤ (k+1)*u := by linarith only [hu,hd,abs_nonneg δ]
  linarith only [sb hd he,mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_right hk hu.le]

lemma Row.bound {a x : Vec n} {i : Fin n} {s : Finset (Fin n)} {t : ℝ}
    (h : Row a x i u s t) (ha : a i ≠ 0) (hu : 0 < u) (h1 : u ≤ 1/2)
    (hs : (s.card:ℝ)*u ≤ 1/2) :
    ∃ ξ : Vec n, (∀ j ∈ s, |ξ j| ≤ 2*s.card*u) ∧
      ∑ j ∈ s, a j*(1+ξ j)*x j = t := by
  induction h with
  | finish t δ hd hx =>
    have hp : 0 < 1+δ := by linarith [(abs_le.mp hd).1]
    refine ⟨fun _ => (0-δ)/(1+δ),?_,?_⟩
    · intro j _
      simpa using undo (k:=0) (δ:=0) hu hd h1 (by simpa using h1) (by simp)
    · rw [Finset.sum_singleton,hx]
      field_simp
      ring
  | @subtract s j hj t δ η hd he tail ih =>
    rw [Finset.card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one] at hs ⊢
    obtain ⟨ξ,hb,eq⟩ := ih (by linarith)
    have hp : 0 < 1+η := by linarith [(abs_le.mp he).1]
    let z := fun l => if l=j then δ else (ξ l-η)/(1+η)
    refine ⟨z,?_,?_⟩
    · intro l hl
      rcases Finset.mem_insert.mp hl with rfl|hl
      · simp only [z,↓reduceIte]
        linarith only [hd,hu,show 0 ≤ (s.card:ℝ)*u by positivity]
      · simp only [z,ite_eq_right (show l ≠ j by rintro rfl; contradiction)]
        exact undo hu he h1 hs (hb l hl)
    · rw [Finset.sum_insert hj,show z j = δ by simp [z]]
      have e : (∑ l ∈ s, a l*(1+z l)*x l)*(1+η) = (t-a j*x j*(1+δ))*(1+η) := by
        rw [← eq,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro l hl
        simp only [z,ite_eq_right (show l ≠ j by rintro rfl; contradiction)]
        field_simp
        ring
      rw [mul_right_cancel₀ hp.ne' e]
      ring

lemma Tri.backward {R : Mat n} {p x : Vec n} (T : Tri R p x u)
    (hr : ∀ i, R i i ≠ 0) (hu : 0 < u) (h1 : u ≤ 1/2) (hn : (n:ℝ)*u ≤ 1/2) :
    Substitution R p x u := by
  choose ξ hb he using fun i => (T i).bound (hr i) hu h1 (by simpa using hn)
  refine ⟨Matrix.of fun i j => R i j * ξ i j,?_,?_⟩
  · ext i
    rw [← he i]
    simp only [Matrix.mulVec,dotProduct]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.add_apply,Matrix.of_apply]
    ring
  · intro i j
    rw [Matrix.of_apply,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa [dotErr] using hb i j (Finset.mem_univ _))
      (abs_nonneg _)

def Operations (A : Rect m n) (R : Mat n) (u : ℝ) (op : ℕ → Vec n → Vec n) :=
  ∀ i p, ∃ (x : Vec n) (D : Fin m → DotNoise u) (E : Fin n → DotNoise u),
    Tri R p x u ∧ Tri Rᵀ (roundedMV Aᵀ (roundedMV A x D) E) (op i p) u

end IE43.Catalog
