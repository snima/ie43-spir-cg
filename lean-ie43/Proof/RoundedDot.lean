/- Authors: Nima Sahraneshinsamani -/
import Proof.SpirCutoff

noncomputable section
namespace IE43.Cutoff
open Proof Matrix
set_option maxHeartbeats 1500000
variable {n m : ℕ} {u : ℝ}

/-- Left-to-right accumulation, starting from the rounded first product. -/
def accum (a e f : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (accum a e f k + a k*(1+e k))*(1+f k)

lemma accumulation (hu : 0 < u) (a e f : ℕ → ℝ) (hf : f 0 = 0)
    (he : ∀ i, |e i| ≤ u) (hg : ∀ i, |f i| ≤ u)
    (k : ℕ) (hk : k*u ≤ 1/2) :
    |accum a e f k - ∑ i ∈ Finset.range k, a i| ≤
      2*k*u*(∑ i ∈ Finset.range k, |a i|) := by
  induction k with
  | zero => simp [accum]
  | succ k ih =>
    rw [accum,Finset.sum_range_succ,Finset.sum_range_succ]
    push_cast at hk ⊢
    have hku : k*u ≤ 1/2 := by linarith
    have hu1 : u ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hu.le]
    by_cases hz : k = 0
    · subst k
      simp only [accum,hf,Finset.range_zero,Finset.sum_empty,zero_add,add_zero,mul_one,Nat.cast_zero]
      rw [show a 0*(1+e 0)-a 0 = a 0*e 0 by ring,abs_mul]
      linarith only [mul_le_mul_of_nonneg_left (he 0) (abs_nonneg (a 0)),mul_nonneg hu.le (abs_nonneg (a 0))]
    let s := ∑ i ∈ Finset.range k, a i
    let l := ∑ i ∈ Finset.range k, |a i|
    let r := accum a e f k
    have hn : 0 ≤ l := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hl : |s| ≤ l := Finset.abs_sum_le_sum_abs _ _
    have hr : |r-s| ≤ 2*k*u*l := ih hku
    have hr' : |r| ≤ 2*l := by
      have h := abs_add_le (r-s) s
      rw [sub_add_cancel] at h
      linarith only [h,hl,hr,mul_le_mul_of_nonneg_right hku hn]
    have h1 : |a k*(1+e k)| ≤ 2*|a k| := by
      rw [abs_mul]
      have h2 : |1+e k| ≤ 2 := by rw [abs_le]; constructor <;> linarith [(abs_le.mp (he k)).1,(abs_le.mp (he k)).2]
      linarith only [mul_le_mul_of_nonneg_left h2 (abs_nonneg (a k))]
    have h2 : |(r+a k*(1+e k))*f k| ≤ (2*l+2*|a k|)*u := by
      rw [abs_mul]
      exact mul_le_mul ((abs_add_le _ _).trans (add_le_add hr' h1)) (hg k) (abs_nonneg _) (by positivity)
    have h3 : |a k*e k| ≤ |a k| * u := by rw [abs_mul]; gcongr; exact he k
    have h4 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    change |(r+a k*(1+e k))*(1+f k)-(s+a k)| ≤ 2*((k:ℝ)+1)*u*(l+|a k|)
    rw [show (r+a k*(1+e k))*(1+f k)-(s+a k) =
        (r-s)+a k*e k+(r+a k*(1+e k))*f k by ring]
    apply (abs_add_le _ _).trans
    apply (add_le_add ((abs_add_le _ _).trans (add_le_add hr h3)) h2).trans
    linarith only [mul_le_mul_of_nonneg_right h4 (mul_nonneg hu.le (abs_nonneg (a k))),
      mul_nonneg hu.le (abs_nonneg (a k))]

def terms (x y : Vec n) (i : ℕ) := if h : i < n then x ⟨i,h⟩*y ⟨i,h⟩ else 0

structure DotNoise (u : ℝ) where
  e : ℕ → ℝ
  f : ℕ → ℝ
  first : f 0 = 0
  prod : ∀ j, |e j| ≤ u
  sum : ∀ j, |f j| ≤ u

def roundedDot (D : DotNoise u) (x y : Vec n) := accum (terms x y) D.e D.f n

lemma dot_error (D : DotNoise u) (x y : Vec n) (hu : 0 < u) (hn : n*u ≤ 1/2) :
    |roundedDot D x y - dot x y| ≤ dotErr n u*norm x*norm y := by
  have h := accumulation hu (terms x y) D.e D.f D.first D.prod D.sum n hn
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range] at h
  have he (i : Fin n) : terms x y i.val = x i*y i := by unfold terms; split <;> first | rfl | omega
  simp only [he,abs_mul] at h
  have hv (z : Vec n) : norm (fun i : Fin n => |z i|) = norm z := by simp [norm,normSq,sq_abs]
  have hh := abs_dot_le (fun i => |x i|) (fun i => |y i|)
  rw [hv,hv] at hh
  rw [mul_assoc (dotErr n u)]
  exact h.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) (by positivity))

lemma component_bound {x y : Vec n} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, |x i| ≤ a*|y i|) : norm x ≤ a*norm y := by
  apply le_of_sq_le_sq _ (mul_nonneg ha (Proof.norm_nonneg _))
  rw [mul_pow,norm_sq,norm_sq,normSq,normSq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hh := pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa [mul_pow,sq_abs] using hh

structure PairNoise (n : ℕ) (u : ℝ) where
  e : Vec n
  f : Vec n
  prod : ∀ i, |e i| ≤ u
  sum : ∀ i, |f i| ≤ u

def updateError (D : PairNoise n u) (x : Vec n) (a : ℝ) (p : Vec n) : Vec n := fun i =>
  (x i+(a*p i)*(1+D.e i))*(1+D.f i)-(x i+a*p i)

lemma update_bound (D : PairNoise n u) (x : Vec n) (a : ℝ) (p : Vec n)
    (hu : 0 < u) (hu' : u ≤ 1) :
    norm (updateError D x a p) ≤ 3*u*(norm x+|a| * norm p) := by
  let v : Vec n := fun i => x i*D.f i
  let w : Vec n := fun i => a*p i*(D.e i+D.f i+D.e i*D.f i)
  have e : updateError D x a p = add v w := by ext; simp [updateError,v,w,add]; ring
  have hv : norm v ≤ u*norm x := by
    apply component_bound hu.le
    intro i
    rw [show v i = x i*D.f i from rfl,abs_mul,mul_comm u]
    exact mul_le_mul_of_nonneg_left (D.sum i) (abs_nonneg _)
  have hw : norm w ≤ 3*u*norm (smul a p) := by
    apply component_bound (by positivity)
    intro i
    have h : |D.e i+D.f i+D.e i*D.f i| ≤ 3*u := by
      apply (abs_add_le _ _).trans
      rw [abs_mul]
      have h' := mul_le_mul (D.prod i) (D.sum i) (abs_nonneg _) hu.le
      linarith only [h',abs_add_le (D.e i) (D.f i),D.prod i,D.sum i,mul_le_mul_of_nonneg_left hu' hu.le]
    unfold w smul
    rw [abs_mul,mul_comm (3*u)]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  rw [e]
  rw [Proof.norm_smul] at hw
  linarith only [Proof.norm_add_le v w,hv,hw,mul_nonneg hu.le (Proof.norm_nonneg x)]

/-- Per-operation relative error model for the scalar divisions, both dots,
and three separate multiply-adds. -/
structure Rounding (n : ℕ) (u : ℝ) where
  rho : ℕ → Vec n → DotNoise u
  sigma : ℕ → Vec n → Vec n → DotNoise u
  divA : ℕ → ℝ → ℝ → ℝ
  divB : ℕ → ℝ → ℝ → ℝ
  ops : Fin 3 → ℕ → Vec n → ℝ → Vec n → PairNoise n u
  ba : ∀ i x y, |divA i x y| ≤ u
  bb : ∀ i x y, |divB i x y| ≤ u

def rhoNoise (D : DotNoise u) (x : Vec n) := (roundedDot D x x - normSq x) / normSq x

lemma rho_valid (D : DotNoise u) (x : Vec n) (hu : 0 < u) (hn : n*u ≤ 1/2) :
    |rhoNoise D x| ≤ dotErr n u ∧ normSq x*(1+rhoNoise D x) = roundedDot D x x := by
  have h := dot_error D x x hu hn
  rw [dot_self,mul_assoc,← sq,norm_sq] at h
  unfold rhoNoise
  by_cases hz : normSq x = 0
  · rw [hz,mul_zero,sub_zero,abs_nonpos_iff] at h
    rw [hz,h]
    simp [dotErr]; positivity
  · have hp : 0 < normSq x := lt_of_le_of_ne (by rw [← norm_sq]; positivity) (Ne.symm hz)
    constructor
    · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact h
    · field_simp; ring

def Rounding.arithmetic (L : Rounding n u) (hu : 0 < u) (h1 : u ≤ 1) (hn : n*u ≤ 1/2) :
    Arithmetic n (dotErr n u) u where
  rho i r := rhoNoise (L.rho i r) r
  sigma i p q := roundedDot (L.sigma i p q) p q - dot p q
  divA := L.divA
  divB := L.divB
  axpy k i x a p := updateError (L.ops k i x a p) x a p
  br i r := (rho_valid (L.rho i r) r hu hn).1
  bs i p q := dot_error (L.sigma i p q) p q hu hn
  ba := L.ba
  bb := L.bb
  bv k i x a p := update_bound (L.ops k i x a p) x a p hu h1

lemma actual_dots (L : Rounding n u) (hu : 0 < u) (h1 : u ≤ 1) (hn : n*u ≤ 1/2)
    (op : ℕ → Vec n → Vec n) (i : ℕ) (p r : Vec n) :
    (L.arithmetic hu h1 hn).rr i r = roundedDot (L.rho i r) r r ∧
    (L.arithmetic hu h1 hn).den op i p = roundedDot (L.sigma i p (op i p)) p (op i p) := by
  refine ⟨(rho_valid _ _ hu hn).2,?_⟩
  simp [Arithmetic.den,Rounding.arithmetic]

end IE43.Cutoff
