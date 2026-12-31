/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetBound

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

def horizon (n : ℕ) (ε γ u : ℝ) :=
  if count (noise ε γ) ≤ 200000*n then count (noise ε γ) else stop n u

def price (n : ℕ) (ε γ u : ℝ) :=
  if count (noise ε γ) ≤ 200000*n then cost ε γ u (count (noise ε γ))
  else 10^23*(height n:ℝ)^5*(ε+γ)

lemma price_nn (n : ℕ) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ) :
    0 ≤ price n ε γ u := by
  have hp := hu.trans_le hg
  unfold price cost noise
  split <;> positivity

lemma horizon_bounds (n : ℕ) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : noise ε γ ≤ 1/50000000) :
    horizon n ε γ u ≤ logSteps u ∧ horizon n ε γ u ≤ 200000*n := by
  unfold horizon stop
  split
  · exact ⟨count_log hu (by unfold noise; linarith) hs,by assumption⟩
  · omega

lemma uniform (hn : 0 < n) (tr : FPCGTrace M c ε γ u) (H : Model M ε γ u) {k : ℕ}
    (hk : k ≤ horizon n ε γ u) (term : k = horizon n ε γ u ∨ tr.r k = 0)
    (nz : ∀ i < k, tr.r i ≠ 0) (y : Vec n) (hy : matVec M y = c) :
    (∀ i < k, guards tr i) ∧ norm (sub (tr.x k) y) ≤ price n ε γ u*norm c := by
  unfold horizon at hk term
  unfold price
  split_ifs at hk term ⊢ with h
  · obtain ⟨g,e⟩ := linear_forward tr H hk term nz y hy
    refine ⟨g,e.trans (mul_le_mul_of_nonneg_right ?_ (Proof.norm_nonneg _))⟩
    unfold cost
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) H.hu.le]
  · have hs := count_or_small hn H.he H.bounds.1 h
    refine ⟨?_,ordinary_cg hn H.spec tr H.he H.hu H.hg hs hk term nz y hy⟩
    intro i hi
    have d := active H.spec tr H.he H.hu H.hg hs (hk.trans (min_le_left _ _)) nz i hi
    exact ⟨d.2.1,d.2.2.1⟩

def Stopped (F : Arithmetic n γ u) (op : ℕ → Vec n → Vec n) (c : Vec n) (ε : ℝ) (k : ℕ) :=
  k ≤ horizon n ε γ u ∧ (k = horizon n ε γ u ∨ (F.run op c k).r = 0) ∧
  ∀ i < k, (F.run op c i).r ≠ 0

def Safe (F : Arithmetic n γ u) (op : ℕ → Vec n → Vec n) (c : Vec n) (k : ℕ) :=
  ∀ i < k, F.den op i (F.run op c i).p ≠ 0 ∧ F.rr i (F.run op c i).r ≠ 0

theorem solve (hn : 0 < n) (H : Model M ε γ u) (F : Arithmetic n γ u)
    (op : ℕ → Vec n → Vec n)
    (err : ∀ i p, norm (sub (op i p) (matVec M p)) ≤ ε*norm p)
    (c y : Vec n) (hy : matVec M y = c) :
    ∃ k, Stopped F op c ε k ∧ k ≤ logSteps u ∧ k ≤ 200000*n ∧ Safe F op c k ∧
      norm (sub (F.run op c k).x y) ≤ price n ε γ u*norm c := by
  classical
  let T := horizon n ε γ u
  have ex : ∃ k, k = T ∨ (F.run op c k).r = 0 := ⟨T,Or.inl rfl⟩
  let k := Nat.find ex
  have hk : k ≤ T := Nat.find_min' ex (Or.inl rfl)
  have he : k = T ∨ (F.run op c k).r = 0 := Nat.find_spec ex
  have nz : ∀ i < k, (F.run op c i).r ≠ 0 := fun _ hi hz => Nat.find_min ex hi (Or.inr hz)
  have ht := horizon_bounds n H.he H.hu H.hg H.small
  obtain ⟨g,e⟩ := uniform hn (F.toTrace op c err) H hk he nz y hy
  exact ⟨k,⟨hk,he,nz⟩,hk.trans ht.1,hk.trans ht.2,g,e⟩

variable {m d : ℕ} {A : Rect m n} {R : Mat n} {S : Rect d m} {B Q : Rect d n}
variable {s₀ κ bS q : ℝ}
def D (m n : ℕ) := app m n + 60000*(n:ℝ)
def fullPrice (m n : ℕ) (κ u : ℝ) :=
  2*price n (app m n*(κ*u)) (dotErr n u) u+4*u
def poly (m n : ℕ) :=
  8*(251*D m n+65000*200000*(n:ℝ))+2*10^23*(height n:ℝ)^5*D m n+4

lemma effective (m n : ℕ) (hk : 1 ≤ κ) (hu : 0 < u) :
    noise (app m n*(κ*u)) (dotErr n u) ≤ D m n*(κ*u) := by
  unfold D noise dotErr
  linarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hu.le)]

lemma polynomial_price (m n : ℕ) (hk : 1 ≤ κ) (hu : 0 < u) :
    fullPrice m n κ u ≤ poly m n*(κ*u) := by
  have h := effective m n hk hu
  have hud : u ≤ κ*u := by linarith only [mul_le_mul_of_nonneg_right hk hu.le]
  have hδ := hu.trans_le hud
  have hd : 0 ≤ D m n := by unfold D app; positivity
  have h₁ : 0 ≤ (height n:ℝ)^5*D m n*(κ*u) := by positivity
  have h₂ : 0 ≤ (n:ℝ)*(κ*u) := by positivity
  unfold fullPrice poly price
  split
  next hN =>
    have hNr : (count (noise (app m n*(κ*u)) (dotErr n u)):ℝ) ≤ 200000*n := by exact_mod_cast hN
    unfold cost
    linarith only [h,hud,h₁,mul_le_mul hNr hud hu.le (by positivity)]
  next =>
    have ht : app m n*(κ*u)+dotErr n u ≤ D m n*(κ*u) := by
      unfold noise at h
      linarith only [h,show 0 ≤ dotErr n u by unfold dotErr; positivity]
    linarith only [mul_le_mul_of_nonneg_left ht (pow_nonneg (Nat.cast_nonneg (height n)) 5),
      hud,h₂,mul_nonneg hd hδ.le]

lemma precision (hn : 0 < n) (hm : n ≤ m) (hu : 0 < u) (hs : (m:ℝ)*u ≤ 1/2) :
    u ≤ 1 ∧ (n:ℝ)*u ≤ 1/2 ∧ u ≤ dotErr n u := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hu.le).trans hs
  have he := mul_le_mul_of_nonneg_right hn' hu.le
  unfold dotErr
  exact ⟨by linarith,ht,by linarith⟩

def alg (hn : 0 < n) (hm : n ≤ m) (hu : 0 < u) (hs : (m:ℝ)*u ≤ 1/2)
    (L : Rounding n u) := L.arithmetic hu (precision hn hm hu hs).1 (precision hn hm hu hs).2.1

/-- Uniform in precision. The returned state is fixed by the first-stop predicate.
Only standard kernel backward errors are used as literature inputs. -/
theorem ie43 (hn : 0 < n) (hm : n ≤ m)
    (K : Sketch A R S B Q s₀ κ u bS q) (hu : 0 < u)
    (hsk : (bS+3*q)*(κ*u) ≤ 1/500) (hs : (m:ℝ)*u ≤ 1/2)
    (hd : D m n*(κ*u) ≤ 1/50000000)
    (L : Rounding n u) (op : ℕ → Vec n → Vec n) (kernels : FourKernels A R u op)
    (c c' : Vec n) (input : ∀ i, |c' i-c i| ≤ u * |c i|) :
    let F := alg hn hm hu hs L
    IsUnit R.det ∧ hasSpectralBounds (normal A R) (1/4) 105 ∧
    fullPrice m n κ u ≤ poly m n*(κ*u) ∧
    ∃ k y, Stopped F op c' (app m n*(κ*u)) k ∧ k ≤ logSteps u ∧ k ≤ 200000*n ∧
      Safe F op c' k ∧ matVec (normal A R) y = c ∧
      norm (sub (F.run op c' k).x y) ≤ fullPrice m n κ u*norm c := by
  let F := alg hn hm hu hs L
  have G := K.geometry hu hsk
  have spec := G.spectrum
  obtain ⟨h1,hnu,hg⟩ := precision hn hm hu hs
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
  refine ⟨G.invertible,spec,polynomial_price m n K.cond hu,k,y,st,kl,kd,gd,hy,?_⟩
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

end IE43.LinearBudget
