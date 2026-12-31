/- Authors: Nima Sahraneshinsamani -/
import Proof.Transfer
import Proof.Induction

noncomputable section
namespace IE43.Cutoff
open Proof
set_option maxHeartbeats 1500000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

def height (n : ℕ) := 30*n+1
def budget (n : ℕ) := 3360*height n
def logSteps (u : ℝ) := Nat.ceil (5040 * Real.log (21/u))
def stop (n : ℕ) (u : ℝ) := min (30*n) (logSteps u)
def small (n : ℕ) (ε γ : ℝ) : Prop := (height n : ℝ)^2*(ε+γ) ≤ 1/10^24

lemma height_one (n : ℕ) : 1 ≤ (height n : ℝ) := by
  exact_mod_cast (show 1 ≤ height n by unfold height; omega)

lemma sufficient (he : 0 ≤ ε) (hg : 0 ≤ γ) (hs : small n ε γ) :
    8 * ((105:ℝ)/(1/4)) ≤ (budget n : ℝ) ∧
    ε / (1/4) ≤ 1 / (120 * (105 / (1/4)) * (budget n : ℝ)) ∧
    γ ≤ 1 / (3000 * (105 / (1/4)) ^ 3 * (budget n : ℝ) ^ 2) := by
  have ha := height_one n
  have hb : (0:ℝ) < height n := by linarith
  have hc : (height n:ℝ) ≤ (height n:ℝ)^2 := by nlinarith
  unfold small at hs
  unfold budget
  push_cast
  refine ⟨by linarith, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hs,mul_le_mul_of_nonneg_right hc he,
      mul_nonneg (sq_nonneg (height n:ℝ)) hg]
  · rw [le_div_iff₀ (by positivity)]
    linarith only [hs,mul_nonneg (sq_nonneg (height n:ℝ)) he]

lemma active (spec : hasSpectralBounds M (1/4) 105)
    (tr : FPCGTrace M c ε γ u) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : small n ε γ) {t : ℕ} (ht : t ≤ 30*n) (nz : ∀ i < t, tr.r i ≠ 0) :
    ∀ j < t, StepInv spec tr j ∧
      dot (tr.p j) (tr.q j) + tr.Delta_sigma j ≠ 0 ∧
      normSq (tr.r j) * (1 + tr.theta_rho j) ≠ 0 ∧
      Phi spec.2.2.1 (tr.r (j+1)) ≤ (1-1/(6*(105/(1/4)))) * Phi spec.2.2.1 (tr.r j) := by
  obtain ⟨a,b,d⟩ := sufficient he (hu.le.trans hg) hs
  have hi : ∀ j < t, StepInv spec tr j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      cases j with
      | zero => exact stepInv_zero spec tr
      | succ k =>
        exact stepInv_succ spec tr he hu hg (budget n) a b d
          (by unfold budget height; omega : k+1 ≤ budget n)
          (fun i hi => nz i (by omega)) (fun i hi => ih i (by omega) (by omega))
  intro j hj
  have h := hi j hj
  refine ⟨h,(lemmaA_bounds spec tr he hu hg _ a b d (nz j hj) h).2.1, ?_,
    (lemmaE_contraction spec tr he hu hg _ a b d (nz j hj) h).1⟩
  have hl := height_one n
  have hγ : γ ≤ 1/10^24 := by
    unfold small at hs
    have hh : 1 ≤ (height n:ℝ)^2 := one_le_pow₀ hl
    linarith only [hs,he,mul_le_mul_of_nonneg_right hh (show 0 ≤ ε+γ by linarith)]
  rw [← norm_sq]
  exact mul_ne_zero (pow_ne_zero _ (mt (norm_eq_zero_iff _).mp (nz j hj)))
    (by linarith [(abs_le.mp (tr.theta_rho_bound j)).1])

lemma log_residual (spec : hasSpectralBounds M (1/4) 105) {r : Vec n} (hu : 0 < u)
    {t : ℕ} (ht : logSteps u ≤ t)
    (h : Phi spec.2.2.1 r ≤ (1-1/(6*(105/(1/4))))^t * Phi spec.2.2.1 c) :
    norm r ≤ u * norm c := by
  have hc := (Nat.le_ceil (5040 * Real.log (21/u))).trans
    (show (Nat.ceil (5040 * Real.log (21/u)):ℝ) ≤ t by exact_mod_cast ht)
  have hp : (1-1/(6*(105/(1/4)):ℝ))^t ≤ (u/21)^2 := by
    calc
      _ ≤ Real.exp (-(1/2520)) ^ t := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith [Real.add_one_le_exp (-(1/2520))]
      _ = Real.exp ((t:ℝ)* -(1/2520)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (-(2 * Real.log (21/u))) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        rw [Real.exp_neg,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.exp_nat_mul,
          Real.exp_log (by positivity),← inv_pow,inv_div]
  have h1 := (Phi_bounds spec r).1.trans (h.trans
    (mul_le_mul_of_nonneg_left (Phi_bounds spec c).2 (pow_nonneg (by norm_num) t)))
  apply le_of_sq_le_sq _ (mul_nonneg hu.le (norm_nonneg _))
  rw [mul_pow,norm_sq,norm_sq]
  have ha : 0 ≤ normSq c := by rw [← norm_sq]; positivity
  linarith only [h1, mul_le_mul_of_nonneg_right hp ha,mul_nonneg (sq_nonneg u) ha]

lemma ratio_bound (spec : hasSpectralBounds M (1/4) 105)
    (tr : FPCGTrace M c ε γ u) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : small n ε γ) (nz : ∀ i ≤ 30*n, tr.r i ≠ 0) :
    ∀ i ≤ 30*n, norm (tr.r (30*n)) ≤ 21*norm (tr.r i) := by
  have dec : ∀ j < 30*n, Phi spec.2.2.1 (tr.r (j+1)) ≤ Phi spec.2.2.1 (tr.r j) := by
    intro j hj
    have h := (active spec tr he hu hg hs le_rfl (fun i hi => nz i hi.le) j hj).2.2.2
    have hl := (Phi_bounds spec (tr.r j)).1
    rw [← norm_sq] at hl
    linarith only [h,hl,sq_nonneg (norm (tr.r j))]
  intro i hi
  have anti : ∀ k, i ≤ k → k ≤ 30*n → Phi spec.2.2.1 (tr.r k) ≤ Phi spec.2.2.1 (tr.r i) := by
    intro k h
    induction k, h using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ k h ih => exact fun hh => (dec k hh).trans (ih (by omega))
  refine le_of_sq_le_sq ?_ (mul_nonneg (by norm_num) (Proof.norm_nonneg (tr.r i)))
  rw [mul_pow,norm_sq,norm_sq]
  have h := (Phi_bounds spec (tr.r (30*n))).1.trans
    ((anti _ hi le_rfl).trans (Phi_bounds spec (tr.r i)).2)
  linarith only [h,show 0 ≤ normSq (tr.r i) by rw [← norm_sq]; positivity]

def defectBudget (n : ℕ) (τ : ℝ) := 2*10^17*(height n:ℝ)^3*τ
def reciprocal (n : ℕ) (r : ℕ → Vec n) : Vec (height n) :=
  fun i => norm (r 0)/norm (r i.val)

/-- A sufficient witness in the two spectral bases. No residual estimate is assumed. -/
structure Witness (n : ℕ) (r : ℕ → Vec n) (τ : ℝ) where
  l : Vec n
  t : Vec (height n)
  a : Vec (height n)
  b : Vec (height n)
  h : Vec (height n)
  spectrumM : ∀ i, l i ∈ Set.Icc (1/4:ℝ) 105
  spectrumT : ∀ i, t i ∈ Set.Icc (0:ℝ) 225
  frame : Frame l t a b (defectBudget n τ)
  band : Band (30*n) b t a
  kernel : ∀ j, t j*h j = 0
  start : dot h a = 1
  length : normSq h = normSq (reciprocal n r)

lemma dimension_residual (hn : 0 < n) (spec : hasSpectralBounds M (1/4) 105)
    (tr : FPCGTrace M c ε γ u) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : small n ε γ) (nz : ∀ i ≤ 30*n, tr.r i ≠ 0)
    (R : Witness n tr.r (ε+γ)) :
    norm (tr.r (30*n)) ≤ 4*10^21*(height n:ℝ)^5*(ε+γ)*norm c := by
  have hγ := hu.le.trans hg
  have ht := add_nonneg he hγ
  have hh : norm (tr.r (30*n))^2*normSq R.h ≤ (21*norm c)^2*height n := by
    rw [R.length,normSq,Finset.mul_sum]
    calc
      _ ≤ ∑ _ : Fin (height n), (21*norm c)^2 := by
        apply Finset.sum_le_sum
        intro i _
        have hi : i.val ≤ 30*n := Nat.le_of_lt_succ i.isLt
        have hp : 0 < norm (tr.r i.val) := lt_of_le_of_ne (Proof.norm_nonneg _)
          (Ne.symm (mt (norm_eq_zero_iff _).mp (nz _ hi)))
        have hl := ratio_bound spec tr he hu hg hs nz i.val hi
        rw [← mul_pow,reciprocal,tr.init_r]
        apply pow_le_pow_left₀ (mul_nonneg (Proof.norm_nonneg _) (div_nonneg (Proof.norm_nonneg _) hp.le))
        rw [← mul_div_assoc,div_le_iff₀ hp]
        nlinarith only [mul_le_mul_of_nonneg_right hl (Proof.norm_nonneg c)]
      _ = _ := by simp [mul_comm]
  have h := short_cutoff hn R.spectrumM R.spectrumT (by unfold defectBudget; positivity)
    R.frame R.band R.kernel R.start (Proof.norm_nonneg _) (Proof.norm_nonneg _) hh
  apply h.trans
  have nh : (30:ℝ)*n ≤ height n := by unfold height; push_cast; linarith
  unfold defectBudget
  have hc := Proof.norm_nonneg c
  have hmul := mul_le_mul_of_nonneg_right nh
    (show 0 ≤ (height n:ℝ)^4*(ε+γ)*norm c by positivity)
  linarith only [hmul,show 0 ≤ (height n:ℝ)^5*(ε+γ)*norm c by positivity]

theorem cutoff_forward (hn : 0 < n) (spec : hasSpectralBounds M (1/4) 105)
    (tr : FPCGTrace M c ε γ u) (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ)
    (hs : small n ε γ) {k : ℕ} (hk : k ≤ stop n u)
    (term : k = stop n u ∨ tr.r k = 0) (nz : ∀ i < k, tr.r i ≠ 0)
    (cert : k = 30*n → tr.r k ≠ 0 → Nonempty (Witness n tr.r (ε+γ)))
    (y : Vec n) (hy : matVec M y = c) :
    norm (sub (tr.x k) y) ≤ 10^23*(height n:ℝ)^5*(ε+γ)*norm c := by
  have hγ := hu.le.trans hg
  have hτ := add_nonneg he hγ
  have hc := Proof.norm_nonneg c
  have ht := hk.trans (min_le_left (30*n) (logSteps u))
  obtain ⟨a,b,d⟩ := sufficient he hγ hs
  obtain ⟨hp,hgap⟩ := stepInv_all spec tr he hu hg (budget n) a b d k
    (by unfold budget height; omega) nz
  have hH := height_one n
  have h1 : 1 ≤ (height n:ℝ)^5 := one_le_pow₀ hH
  have h2 : (k:ℝ) ≤ (height n:ℝ)^5 := by
    apply le_trans (b := (height n:ℝ))
    · exact_mod_cast (show k ≤ height n by unfold height; omega)
    · simpa using pow_le_pow_right₀ hH (show 1 ≤ 5 by decide)
  have he' := mul_le_mul_of_nonneg_right h1 he
  have hg' := mul_le_mul_of_nonneg_right h1 hγ
  have hr : norm (tr.r k) ≤ 4*10^21*(height n:ℝ)^5*(ε+γ)*norm c := by
    by_cases hz : tr.r k = 0
    · rw [(norm_eq_zero_iff _).mpr hz]
      positivity
    have eq := term.resolve_right hz
    by_cases hdim : k = 30*n
    · obtain ⟨R⟩ := cert hdim hz
      subst hdim
      exact dimension_residual hn spec tr he hu hg hs (fun i hi =>
        (lt_or_eq_of_le hi).elim (nz i) (fun hi' => hi'.symm ▸ hz)) R
    have hlog : logSteps u ≤ k := by unfold stop at eq; omega
    apply (log_residual spec hu hlog hp).trans
    apply mul_le_mul_of_nonneg_right _ hc
    linarith only [he',hg',he,hγ,hg]
  have hg2 : norm (gap tr k) ≤ 10^11*(height n:ℝ)^5*(ε+γ)*norm c := by
    apply hgap.trans
    apply mul_le_mul_of_nonneg_right _ hc
    linarith only [he',hg',he,hγ,hg,mul_le_mul_of_nonneg_right h2 hu.le,
      mul_le_mul_of_nonneg_left hg (pow_nonneg (Nat.cast_nonneg (height n)) 5)]
  have hid : matVec M (sub (tr.x k) y) = sub (gap tr k) (tr.r k) := by
    unfold gap
    rw [matVec_sub,hy]
    ext i
    unfold sub
    ring
  have hm := norm_Minv_le spec (sub (gap tr k) (tr.r k))
  rw [← hid,Minv_matVec spec] at hm
  rw [hid] at hm
  linarith only [hm,Proof.norm_sub_le (gap tr k) (tr.r k),hr,hg2,
    show 0 ≤ (height n:ℝ)^5*(ε+γ)*norm c by positivity]

end IE43.Cutoff
