/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetUniform

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

namespace Alex
open Matrix
def unit64 : ℝ := 1/2^53
def weights (i : Fin 64) : ℝ := if i.val = 0 then 1/8 else if i.val = 1 then 15/8 else 1
def R : Mat 64 := diagonal weights
lemma weight (i : Fin 64) : 1/8 ≤ weights i ∧ weights i ≤ 15/8 := by
  unfold weights; split_ifs <;> norm_num

lemma sketch : Sketch (1 : Mat 64) R R R 1 1 1 unit64 0 0 := by
  refine ⟨by norm_num,le_rfl,by intro x; simp,by intro x; simp,?_,by intro y; simp,?_,?_,
    le_rfl,le_rfl⟩
  · intro x
    rw [one_mulVec]
    have up : norm (R *ᵥ x) ≤ 19/10*norm x := by
      apply component_bound (by norm_num)
      intro i
      have h := weight i
      rw [R,mulVec_diagonal,abs_mul,abs_of_pos (by linarith [h.1] : 0 < weights i)]
      exact mul_le_mul_of_nonneg_right (by linarith [h.2]) (abs_nonneg _)
    have lo : norm x ≤ 10*norm (R *ᵥ x) := by
      apply component_bound (by norm_num)
      intro i
      have h := weight i
      rw [R,mulVec_diagonal,abs_mul,abs_of_pos (by linarith [h.1] : 0 < weights i)]
      linarith only [mul_le_mul_of_nonneg_right h.1 (abs_nonneg (x i)),abs_nonneg (x i)]
    exact ⟨by linarith,up⟩
  · intro x; simp [sub,norm,normSq]
  · intro a _ x; simp [sub,norm,normSq]

lemma upos : 0 < unit64 := by norm_num [unit64]
lemma mu : (64:ℝ)*unit64 ≤ 1/2 := by norm_num [unit64]
lemma admissible : D 64 64*(1*unit64) ≤ 1/50000000 := by norm_num [D,app,unit64]

def l := noise (app 64 64*(1*unit64)) (dotErr 64 unit64)
lemma lexact : l = 64971/4398046511104 := by norm_num [l,noise,app,dotErr,unit64]
lemma horizon_bound : count l ≤ 44000 := by
  have hp : 0 < l := by rw [lexact]; norm_num
  have h := logMajor (show 0 < 21/l by positivity) 31 (by rw [lexact]; norm_num)
  rw [count,Nat.ceil_le]
  norm_num at h ⊢
  linarith only [h]

lemma price_bound : fullPrice 64 64 1 unit64 ≤ 1/30000 := by
  have hh : count l ≤ 200000*64 := by linarith only [horizon_bound]
  unfold fullPrice price
  change 2*(if count l ≤ 200000*64 then cost _ _ _ (count l) else _) + _ ≤ _
  simp only [hh,↓reduceIte,cost]
  have hc : (count l:ℝ) ≤ 44000 := by exact_mod_cast horizon_bound
  change 2*(4*(251*l+65000*(count l:ℝ)*unit64))+4*unit64 ≤ _
  have hx := lexact
  unfold unit64
  linarith only [hx,hc]

def F (L : Rounding 64 unit64) := alg (by norm_num : 0 < 64) le_rfl upos mu L

/-- Componentwise relative errors of the two diagonal divisions. -/
structure Division where
  delta : Vec 64
  bound : ∀ i, |delta i| ≤ unit64

def divide (p : Vec 64) (E : Division) : Vec 64 :=
  fun i => p i/weights i*(1+E.delta i)

lemma substitution (p : Vec 64) (E : Division) : Substitution R p (divide p E) unit64 := by
  let d := fun i => -(weights i*E.delta i)/(1+E.delta i)
  have he (i : Fin 64) : 1/2 ≤ 1+E.delta i := by
    have h := (abs_le.mp (E.bound i)).1
    unfold unit64 at h
    linarith
  refine ⟨diagonal d,?_,?_⟩
  · ext i
    rw [add_mulVec,Pi.add_apply,R,mulVec_diagonal,mulVec_diagonal]
    have h1 : 0 < 1+E.delta i := by linarith [he i]
    have h2 : 0 < weights i := by linarith [(weight i).1]
    unfold d divide
    field_simp
    ring
  · intro i j
    by_cases h : i = j
    · subst j
      rw [R,diagonal_apply_eq,diagonal_apply_eq]
      have hp : 0 < 1+E.delta i := by linarith [he i]
      unfold d
      rw [abs_div,abs_neg,abs_mul,abs_of_pos hp,div_le_iff₀ hp]
      have h1 : |E.delta i| ≤ dotErr 64 unit64*(1+E.delta i) := by
        have h2 : unit64 ≤ dotErr 64 unit64*(1/2) := by norm_num [dotErr,unit64]
        exact (E.bound i).trans (h2.trans (mul_le_mul_of_nonneg_left (he i) (by unfold dotErr; have := upos; positivity)))
      linarith only [mul_le_mul_of_nonneg_left h1 (abs_nonneg (weights i))]
    · simp [R,diagonal_apply_ne _ h]

structure Operations where
  first : ℕ → Vec 64 → Division
  left : ℕ → Vec 64 → Fin 64 → DotNoise unit64
  right : ℕ → Vec 64 → Fin 64 → DotNoise unit64
  last : ℕ → Vec 64 → Division

def applyFour (O : Operations) (i : ℕ) (p : Vec 64) :=
  let x := divide p (O.first i p)
  let y := roundedMV (1 : Mat 64) x (O.left i p)
  let z := roundedMV (1 : Mat 64)ᵀ y (O.right i p)
  divide z (O.last i p)

lemma four (O : Operations) : FourKernels (1 : Mat 64) R unit64 (applyFour O) := by
  intro i p
  refine ⟨divide p (O.first i p), O.left i p, O.right i p, substitution _ _,?_⟩
  have h : Rᵀ = R := by simp [R]
  rw [h]; exact substitution _ (O.last i p)

/-- The diagonal example with all input vectors and all admissible roundoff
choices, with no QR-error, solve-error or precision premise to discharge. -/
theorem binary64 (L : Rounding 64 unit64) (O : Operations) (c c' : Vec 64)
    (input : ∀ i, |c' i-c i| ≤ unit64 * |c i|) :
    ∃ k y, k ≤ 44000 ∧ (k = count l ∨ ((F L).run (applyFour O) c' k).r = 0) ∧
      (∀ j < k, ((F L).run (applyFour O) c' j).r ≠ 0) ∧
      Safe (F L) (applyFour O) c' k ∧ matVec (normal (1 : Mat 64) R) y = c ∧
      norm (sub ((F L).run (applyFour O) c' k).x y) ≤ norm c/30000 := by
  obtain ⟨_,_,_,k,y,st,_,_,guard,sol,err⟩ :=
    IE43.LinearBudget.ie43 (by norm_num) le_rfl sketch upos (by norm_num) mu admissible
      L (applyFour O) (four O) c c' input
  have hh : count l ≤ 200000*64 := by linarith only [horizon_bound]
  have e : horizon 64 (app 64 64*(1*unit64)) (dotErr 64 unit64) unit64 = count l := by
    change (if count l ≤ 200000*64 then count l else _) = _
    simp [hh]
  unfold Stopped at st
  rw [e] at st
  exact ⟨k,y,st.1.trans horizon_bound,st.2.1,st.2.2,guard,sol,
    err.trans ((mul_le_mul_of_nonneg_right price_bound (Proof.norm_nonneg c)).trans (by linarith))⟩

end Alex
end IE43.LinearBudget
