/- Authors: Nima Sahraneshinsamani -/
import Proof.ShortFilter

noncomputable section
namespace IE43.Cutoff
open Polynomial Proof
set_option maxHeartbeats 1000000
variable {H n m D : ℕ}

def Band (D : ℕ) (b t a : Vec H) : Prop :=
  ∀ k : ℕ, k < D → ∑ j, b j * t j ^ k * a j = 0

lemma Band.poly {b t a : Vec H} (h : Band D b t a) (p : ℝ[X]) (hp : p.natDegree < D) :
    ∑ j, b j * p.eval (t j) * a j = 0 := by
  conv_lhs => arg 2; ext j; rw [p.as_sum_range_C_mul_X_pow,eval_finsetSum]
  simp only [Finset.mul_sum, Finset.sum_mul,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i hi
  have hh := h i (lt_of_lt_of_le (Finset.mem_range.mp hi) hp)
  rw [← mul_zero (p.coeff i), ← hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma scalar_dd (p : ℝ[X]) (x y : ℝ) :
    (y-x)*δ p x y = p.eval y - p.eval x := by
  simpa [δ] using congrArg (Polynomial.eval y) (dd_eq p x)

def applyRows (R : Fin m → Vec H) (w : Vec H) : Vec m := fun i => dot (R i) w
def filtered (p : ℝ[X]) (t a : Vec H) : Vec H := fun j => p.eval (t j)*a j

/-- Only the projected defect e is charged. The multiple of b may be arbitrarily large. -/
theorem row_transfer {p : ℝ[X]} {b t a r e : Vec H} {x c : ℝ}
    (hD : 0 < D) (hp : p.natDegree ≤ D) (hb : Band D b t a)
    (defect : ∀ j, (x-t j)*r j = e j + c*b j) :
    dot r (filtered p t a) = p.eval x * dot r a - dot e (fun j => δ p x (t j)*a j) := by
  have hd : (dd p x).natDegree < D := by
    rw [dd,natDegree_divByMonic p (monic_X_sub_C x),natDegree_X_sub_C]; omega
  have h := hb.poly (dd p x) hd
  unfold dot filtered
  conv_rhs => rw [← sub_zero (_ - _), ← mul_zero c, ← h]
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change r j * (p.eval (t j) * a j) =
    p.eval x * (r j * a j) - e j * (δ p x (t j)*a j) - c*(b j*δ p x (t j)*a j)
  linear_combination -(r j * a j) * scalar_dd p x (t j) -
    (δ p x (t j) * a j) * defect j

theorem transfer {p : ℝ[X]} {b t a : Vec H} {u c : Vec m} {R E : Fin m → Vec H}
    {L J : ℝ} (hD : 0 < D) (hp : p.natDegree ≤ D) (hb : Band D b t a)
    (ha : normSq a = 1) (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hd : ∀ i j, |δ p (u i) (t j)| ≤ L)
    (defect : ∀ i j, (u i-t j)*R i j = E i j + c i*b j)
    (fro : ∑ i, normSq (E i) ≤ J^2) (kill : ∀ i, p.eval (u i)*dot (R i) a = 0) :
    norm (applyRows R (filtered p t a)) ≤ L*J := by
  apply le_of_sq_le_sq _ (mul_nonneg hL hJ)
  rw [norm_sq, mul_pow, mul_comm (L^2)]
  apply le_trans _ (mul_le_mul_of_nonneg_right fro (sq_nonneg L))
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [applyRows,row_transfer hD hp hb (defect i), kill i,zero_sub,neg_sq]
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i)
    (fun j => δ p (u i) (t j)*a j)).trans
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ ≤ ∑ j, L^2 * a j^2 := by
      apply Finset.sum_le_sum
      intro j _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr ((hd i j).trans (le_abs_self L))) (sq_nonneg _)
    _ = L^2 := by rw [← Finset.mul_sum]; change L^2*normSq a = _; rw [ha,mul_one]

/-- The moment condition follows from the one-sided bandwidth of the matrix
in the original coordinates and its eigenvector equations. -/
theorem band_of_tridiagonal {t : Vec H} {B T : Fin H → Vec H} (first last : Fin H)
    (hf : first.val = 0) (hl : last.val = D)
    (band : ∀ i r : Fin H, r.val+1 < i.val → T i r = 0)
    (eig : ∀ i j, B i j*t j = ∑ r, T i r * B r j)
    (orth : ∀ i, i ≠ first → dot (B i) (B first) = 0) :
    Band D (B last) t (B first) := by
  suffices h : ∀ k : ℕ, ∀ i : Fin H, k < i.val →
      ∑ j, B i j*t j^k*B first j = 0 from fun k hk => h k last (hl.symm ▸ hk)
  intro k
  induction k with
  | zero =>
    intro i hi
    simpa [dot] using orth i (by intro h; rw [h,hf] at hi; omega)
  | succ k ih =>
    intro i hi
    simp only [pow_succ',← mul_assoc,eig,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : k < r.val
    · rw [← mul_zero (T i r),← ih r hr,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    · simp [band i r (by omega)]

lemma kernel_preserved {h t a : Vec H} {p : ℝ[X]} (hp : p.eval 0 = 1)
    (hk : ∀ j, t j*h j = 0) (hh : dot h a = 1) : dot h (filtered p t a) = 1 := by
  rw [← hh]
  apply Finset.sum_congr rfl
  intro j _
  rcases mul_eq_zero.mp (hk j) with hj|hj <;> simp [filtered,hj,hp]

lemma gram_bound {V : Fin n → Vec H} {U : Fin H → Vec H} {w : Vec H} {W : ℝ}
    (gram : normSq (applyRows V w) = normSq w + 2*dot w (applyRows U w))
    (hv : norm (applyRows V w) ≤ W) (hu : norm (applyRows U w) ≤ W) :
    norm w ≤ 3*W := by
  have hw := (norm_nonneg _).trans hv
  have a := (neg_le_abs (dot w (applyRows U w))).trans
    ((abs_dot_le _ _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _)))
  rw [← norm_sq,← norm_sq] at gram
  by_contra! h
  nlinarith only [gram,a,pow_le_pow_left₀ (norm_nonneg _) hv 2,
    mul_pos (sub_pos.mpr h) (show 0 < norm w+W by linarith),sq_nonneg W]

/-- Matrices in orthonormal spectral coordinates. The two missing columns
become multiples of the same row b. -/
structure Frame (l : Vec n) (t a b : Vec H) (J : ℝ) where
  V : Fin n → Vec H
  U : Fin H → Vec H
  E : Fin n → Vec H
  F : Fin H → Vec H
  c : Vec n
  d : Vec H
  unitStart : normSq a = 1
  vanish : ∀ i, dot (U i) a = 0
  gram : ∀ w, normSq (applyRows V w) = normSq w + 2*dot w (applyRows U w)
  defectV : ∀ i j, (l i-t j)*V i j = E i j + c i*b j
  defectU : ∀ i j, (t i-t j)*U i j = F i j + d i*b j
  froV : ∑ i, normSq (E i) ≤ J^2
  froU : ∑ i, normSq (F i) ≤ J^2

theorem short_cutoff {l : Vec n} {t a b h : Vec H} {J s₀ sD : ℝ}
    (hn : 0 < n) (hl : ∀ i, l i ∈ Set.Icc (1/4:ℝ) 105)
    (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 225) (hJ : 0 ≤ J)
    (R : Frame l t a b J) (hb : Band (30*n) b t a)
    (hk : ∀ j, t j*h j = 0) (ha : dot h a = 1)
    (h₀ : 0 ≤ s₀) (hD : 0 ≤ sD) (hh : sD^2*normSq h ≤ (21*s₀)^2*H) :
    sD ≤ 63*H*(7300*n*J)*s₀ := by
  obtain ⟨p,hp,p0,pl,hd⟩ := filter_exists l (fun i => (hl i).1)
  have Dpos : 0 < 30*n := by omega
  have Lpos : 0 ≤ 7300*(n:ℝ) := by positivity
  have hL : ∀ i, l i ∈ Set.Icc (0:ℝ) 225 := fun i =>
    ⟨by linarith [(hl i).1], by linarith [(hl i).2]⟩
  have hv := transfer Dpos hp hb R.unitStart Lpos hJ
    (fun i j => (hd _ _ (hL i) (ht j)).2) R.defectV R.froV (by simp [pl])
  have hu := transfer Dpos hp hb R.unitStart Lpos hJ
    (fun i j => (hd _ _ (ht i) (ht j)).2) R.defectU R.froU (by simp [R.vanish])
  have hw := gram_bound (R.gram _) hv hu
  have lower := abs_dot_le h (filtered p t a)
  rw [kernel_preserved p0 hk ha,abs_one] at lower
  have upper : sD*norm h ≤ 21*s₀*H := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,norm_sq,mul_pow]
    have hH : (H:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show H ≤ H^2 by nlinarith)
    exact hh.trans (mul_le_mul_of_nonneg_left hH (sq_nonneg _))
  calc
    sD = sD*1 := by ring
    _ ≤ sD*(norm h*norm (filtered p t a)) := mul_le_mul_of_nonneg_left lower hD
    _ = sD*norm h*norm (filtered p t a) := by ring
    _ ≤ (21*s₀*H)*(3*(7300*n*J)) := mul_le_mul upper hw (norm_nonneg _) (by positivity)
    _ = _ := by ring
end IE43.Cutoff
