/- Authors: Nima Sahraneshinsamani -/
import Proof.Bridge
import Proof.Stable

/-! The hypotheses of the two general statements can hold together, and fused multiply-add
is a special case of the operation model. -/

noncomputable section
namespace IE43.Realizable
open Matrix Proof
variable {m n d : ℕ} {u : ℝ}

/-- With product errors zero, the dot product is a loop of fused multiply-adds. -/
lemma fma_dot (a f : ℕ → ℝ) (k : ℕ) :
    Spir.accumulate a 0 f (k+1) = (Spir.accumulate a 0 f k + a k)*(1+f k) := by
  simp [Spir.accumulate]

/-- With product errors zero, the vector update is a fused multiply-add in each entry. -/
lemma fma_axpy (N : Spir.PairNoise n u) (h : N.e = 0) (x : Vec n) (a : ℝ) (p : Vec n)
    (i : Fin n) : Spir.roundedAxpy N x a p i = (x i+a*p i)*(1+N.f i) := by
  simp [Spir.roundedAxpy,h]

def dotZero (hu : 0 ≤ u) : Spir.DotNoise u :=
  ⟨0,0,rfl,fun _ => by simpa using hu,fun _ => by simpa using hu⟩
def pairZero (hu : 0 ≤ u) : Spir.PairNoise n u :=
  ⟨0,0,fun _ => by simpa using hu,fun _ => by simpa using hu⟩
def cgZero (hu : 0 ≤ u) : Spir.CGNoise n u :=
  ⟨fun _ _ => dotZero hu,fun _ _ _ => dotZero hu,fun _ _ _ => 0,fun _ _ _ => 0,
    fun _ _ _ _ _ => pairZero hu,fun _ _ _ => by simpa using hu,fun _ _ _ => by simpa using hu⟩

/-- For all matrices and stored sketches allowed in `Spir.cg_inner_solver`, there are a factor
`R`, an operator and CG errors that meet the remaining hypotheses. -/
theorem operations (hn : 0 < n) (hm : n ≤ m) (hd : n ≤ d) (height : d ≤ n ^ 3)
    {s κ b : ℝ} (hu : 0 < u) (hs : 0 < s) (hκ : 1 ≤ κ) (hb : 0 ≤ b)
    (A : Spir.Rect m n) (S : Spir.Rect d m) (B : Spir.Rect d n)
    (upper : ∀ x, norm (A *ᵥ x) ≤ s * norm x)
    (lower : ∀ x, s * norm x ≤ κ * norm (A *ᵥ x))
    (distortion : ∀ x, (1 - 9 / 10) * norm (A *ᵥ x) ≤ norm (S *ᵥ A *ᵥ x) ∧
      norm (S *ᵥ A *ᵥ x) ≤ (1 + 9 / 10) * norm (A *ᵥ x))
    (sketch : ∀ x, norm (sub (B *ᵥ x) (S *ᵥ A *ᵥ x)) ≤ b * u * s * norm x)
    (small : Spir.dimSmall m n b * (κ * u) ≤ 1) :
    ∃ (R : Mat n) (op : ℕ → Vec n → Vec n) (_ : Spir.CGNoise n u),
      Spir.HouseholderQR hd u B R ∧ Spir.FourFactorApply A R u op := by
  have K : Catalog.Data A S B s κ u b := ⟨hn,hm,hd,height,hu,hs,hκ,upper,lower,
    fun x => ⟨by linarith [(distortion x).1],by linarith [(distortion x).2]⟩,hb,sketch⟩
  have ready := Catalog.ready K small
  have h1 := (LinearBudget.precision hn hm hu ready.rows).1
  obtain ⟨R,hR⟩ := Bridge.qr_exists (u:=u) hd hu.le B
  have dg := Catalog.diagonal K (Bridge.qr h1 hR) ready
  have hdet := (Catalog.geometry K (Bridge.qr h1 hR) ready).invertible
  let z : Vec n → Vec n := fun p => Spir.roundedMatVec Aᵀ
    (Spir.roundedMatVec A (R⁻¹ *ᵥ p) fun _ => dotZero hu.le) fun _ => dotZero hu.le
  refine ⟨R,fun _ p => Rᵀ⁻¹ *ᵥ z p,cgZero hu.le,hR,fun i p =>
    ⟨R⁻¹ *ᵥ p,fun _ => dotZero hu.le,fun _ => dotZero hu.le,?_,?_⟩⟩
  · have h := Bridge.solve_exists hu.le dg (R⁻¹ *ᵥ p)
    rwa [mulVec_mulVec,mul_nonsing_inv R hdet,one_mulVec] at h
  · have h := Bridge.solve_exists hu.le (T:=Rᵀ) (fun i => dg i) (Rᵀ⁻¹ *ᵥ z p)
    rwa [mulVec_mulVec,mul_nonsing_inv Rᵀ (by rwa [det_transpose]),one_mulVec] at h

/-- A case of `Spir.cg_inner_solver_stable`: identity matrices and exact kernels. -/
theorem stable (hu : 0 ≤ u) {a g q : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) (hq : 0 ≤ q) :
    Spir.StableQR (1 : Mat n) 1 q u 1 ∧
    Spir.StableApply (1 : Spir.Rect n n) 1 a u 1 (fun _ p => p) ∧
    Nonempty (Spir.StableCG n g u) := by
  have z (x : Vec n) : norm (sub x x) = 0 := by simp [norm,normSq,sub]
  have nn := Proof.norm_nonneg (n:=n)
  have sol (p : Vec n) : Spir.StableSolve (1 : Mat n) p p a u 1 :=
    ⟨0,by simp,fun v => by
      rw [zero_mulVec,show norm (0 : Vec n) = 0 by simp [norm,normSq]]
      have := nn v
      positivity⟩
  refine ⟨⟨1,by simp,fun x => ?_⟩,fun i p => ⟨p,p,p,sol p,?_,?_,?_⟩,
    ⟨⟨fun _ _ => dot,fun _ _ x y => x/y,fun _ _ x α p => add x (smul α p),?_,?_,?_⟩⟩⟩
  · rw [one_mulVec,one_mulVec,z]
    have := nn x
    positivity
  · rw [one_mulVec,z]
    have := nn p
    positivity
  · rw [transpose_one,one_mulVec,z]
    have := nn p
    positivity
  · rw [transpose_one]; exact sol p
  · intro _ _ x y
    rw [sub_self,abs_zero]
    have := nn x
    have := nn y
    positivity
  · intro _ _ x y
    rw [sub_self,abs_zero]
    positivity
  · intro _ _ x α p
    rw [z]
    have := nn x
    have := nn p
    positivity

end IE43.Realizable
