/- Authors: Nima Sahraneshinsamani -/
import Proof.Spectral

noncomputable section
namespace IE43.Cutoff
open Polynomial
set_option maxHeartbeats 1500000

def dd (p : ℝ[X]) (a : ℝ) := p /ₘ (X - C a)
lemma dd_eq (p : ℝ[X]) (a : ℝ) : (X - C a)*dd p a = p - C (p.eval a) := by
  have h := modByMonic_add_div p (X-C a)
  rw [modByMonic_X_sub_C_eq_C_eval] at h
  exact eq_sub_of_add_eq (by rw [add_comm]; exact h)

def δ (p : ℝ[X]) (a b : ℝ) := (dd p a).eval b
lemma dmul (p q : ℝ[X]) (a b : ℝ) :
    δ (p*q) a b = p.eval a * δ q a b + δ p a b * q.eval b := by
  have h : dd (p*q) a = C (p.eval a) * dd q a + dd p a * q := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [dd_eq, eval_mul, map_mul, mul_add, mul_left_comm _ (C _), dd_eq, ← mul_assoc, dd_eq]
    ring
  simp [δ,h]
lemma dsub (p q : ℝ[X]) (a b : ℝ) : δ (p-q) a b = δ p a b - δ q a b := by
  have h : dd (p-q) a = dd p a - dd q a := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [dd_eq, eval_sub, map_sub, mul_sub, dd_eq, dd_eq]
    ring
  simp [δ,h]
lemma dc (x a b : ℝ) : δ (C x) a b = 0 := by
  have h : dd (C x) a = 0 := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [dd_eq, eval_C, sub_self, mul_zero]
  simp [δ,h]
lemma dx (a b : ℝ) : δ X a b = 1 := by
  have h : dd X a = 1 := by
    apply mul_left_cancel₀ (X_sub_C_ne_zero a)
    rw [dd_eq, eval_X, mul_one]
  simp [δ,h]
lemma dsq (p : ℝ[X]) (a b : ℝ) :
    δ (p^2) a b = (p.eval a+p.eval b)*δ p a b := by
  rw [sq, dmul]; ring

def s : ℝ[X] := C (1/225:ℝ)*X
def y := C (4:ℝ)*s*(C 1-s)
def g := C (3:ℝ)-C 4*y
def z := y*g^2
def q := C (5:ℝ)-z*(C 20-C 16*z)
def filt := (C 1-s)*(C (1/3:ℝ)*g)^2*(C (1/5:ℝ)*q)^2
def block (l : ℝ) := (C 1-C l⁻¹*X)*filt

lemma bdeg (l : ℝ) : (block l).natDegree ≤ 30 := by
  unfold block filt q z g y s
  compute_degree

lemma vals {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 225) :
    s.eval x ∈ Set.Icc (0:ℝ) 1 ∧ y.eval x ∈ Set.Icc (0:ℝ) 1 ∧
    |g.eval x| ≤ 3 ∧ z.eval x ∈ Set.Icc (0:ℝ) 1 ∧ |q.eval x| ≤ 5 ∧
    filt.eval x ∈ Set.Icc (0:ℝ) 1 ∧ 4*x*filt.eval x ≤ 1 := by
  have hs : s.eval x = 1/225*x := by simp [s]
  have hy : y.eval x = 4*s.eval x*(1-s.eval x) := by simp [y]
  have hg : g.eval x = 3-4*y.eval x := by simp [g]
  have hz : z.eval x = y.eval x*g.eval x^2 := by simp [z]
  have hq : q.eval x = 5-z.eval x*(20-16*z.eval x) := by simp [q]
  have hf : filt.eval x = (1-s.eval x)*(1/3*g.eval x)^2*(1/5*q.eval x)^2 := by simp [filt]
  have a : s.eval x ∈ Set.Icc (0:ℝ) 1 := by constructor <;> linarith [hx.1,hx.2]
  have b : y.eval x ∈ Set.Icc (0:ℝ) 1 := by
    rw [hy]; constructor <;> nlinarith [a.1,a.2,sq_nonneg (1-2*s.eval x)]
  have c : |g.eval x| ≤ 3 := by rw [abs_le]; constructor <;> linarith [b.1,b.2]
  have d : z.eval x ∈ Set.Icc (0:ℝ) 1 := by
    rw [hz]; refine ⟨mul_nonneg b.1 (sq_nonneg _), ?_⟩
    rw [hg]
    nlinarith only [mul_nonneg (sub_nonneg.mpr b.2) (sq_nonneg (1-4*y.eval x))]
  have e : |q.eval x| ≤ 5 := by
    rw [hq,abs_le]; constructor <;> nlinarith [d.1,d.2,sq_nonneg (8*z.eval x-5)]
  refine ⟨a,b,c,d,e,?_,?_⟩
  · rw [hf]
    have ag : (1/3*g.eval x)^2 ≤ 1 := by
      nlinarith only [sq_le_sq.mpr (c.trans (le_abs_self _))]
    have aq : (1/5*q.eval x)^2 ≤ 1 := by
      nlinarith only [sq_le_sq.mpr (e.trans (le_abs_self _))]
    have aa := sub_nonneg.mpr a.2
    exact ⟨mul_nonneg (mul_nonneg aa (sq_nonneg _)) (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) ((mul_le_of_le_one_left (sq_nonneg _)
        (show 1-s.eval x ≤ 1 by linarith [a.1])).trans ag)).trans aq⟩
  · have eq : 4*x*filt.eval x = z.eval x*q.eval x^2 := by
      rw [hf,hz,hy,hs]; ring
    rw [eq,hq]
    nlinarith only [mul_nonneg (sub_nonneg.mpr d.2) (sq_nonneg (1-12*z.eval x+16*z.eval x^2))]

private lemma mb {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x*y| ≤ a*b :=
  (abs_mul x y).trans_le (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h))
private lemma ab {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le x y).trans (add_le_add h k)
private lemma unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : |x| ≤ 1 :=
  (abs_of_nonneg h.1).trans_le h.2
private lemma step {p r : ℝ[X]} {a b A B L K : ℝ}
    (ha : |p.eval a| ≤ A) (hb : |r.eval b| ≤ B)
    (hp : |δ p a b| ≤ L) (hr : |δ r a b| ≤ K) :
    |δ (p*r) a b| ≤ A*K+L*B := by
  rw [dmul]; exact ab (mb ha hr) (mb hp hb)
private lemma sqstep {p : ℝ[X]} {a b A L : ℝ}
    (ha : |p.eval a| ≤ A) (hb : |p.eval b| ≤ A)
    (hp : |δ p a b| ≤ L) : |δ (p^2) a b| ≤ (A+A)*L := by
  rw [dsq]; exact mb (ab ha hb) hp

lemma fdiff {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 225) (hb : b ∈ Set.Icc (0:ℝ) 225) :
    |δ filt a b| ≤ 5 := by
  obtain ⟨sa,ya,ga,za,qa,_,_⟩ := vals ha
  obtain ⟨sb,yb,gb,zb,qb,_,_⟩ := vals hb
  have ds : δ s a b = 1/225 := by rw [s,dmul,dx,dc,eval_C]; ring
  have dy : |δ y a b| ≤ 4/225 := by
    have eq : δ y a b = 4*(1-s.eval a-s.eval b)*(1/225) := by
      rw [y,dmul,dmul,dsub,dc,dc,ds,eval_mul,eval_C,eval_sub,eval_C]; ring
    rw [eq,abs_le]; constructor <;> linarith [sa.1,sa.2,sb.1,sb.2]
  have dg : |δ g a b| ≤ 16/225 := by
    rw [g,dsub,dc,dmul,dc,eval_C,abs_le]
    constructor <;> linarith [(abs_le.mp dy).1,(abs_le.mp dy).2]
  have dz : |δ z a b| ≤ 132/225 := by
    have h : |(g^2).eval b| ≤ 3*3 := by rw [eval_pow,sq]; exact mb gb gb
    exact (step (unit ya) h dy (sqstep ga gb dg)).trans (by norm_num)
  have dq : |δ q a b| ≤ 20*(132/225) := by
    have eq : δ q a b = (16*(z.eval a+z.eval b)-20)*δ z a b := by
      rw [q,dsub,dc,dmul,dsub,dc,dmul,dc,eval_C,eval_sub,eval_C,eval_mul,eval_C]; ring
    rw [eq]; apply mb _ dz
    rw [abs_le]; constructor <;> linarith [za.1,za.2,zb.1,zb.2]
  have scale {p : ℝ[X]} {x v : ℝ} (c : ℝ) (hc : 0 ≤ c) (h : |p.eval x| ≤ v) :
      |(C c*p).eval x| ≤ c*v := by
    rw [eval_mul,eval_C,abs_mul,abs_of_nonneg hc]; gcongr
  have dscale {p : ℝ[X]} {v : ℝ} (c : ℝ) (hc : 0 ≤ c) (h : |δ p a b| ≤ v) :
      |δ (C c*p) a b| ≤ c*v := by
    rw [dmul,dc,eval_C,zero_mul,add_zero,abs_mul,abs_of_nonneg hc]; gcongr
  have G := sqstep (scale (1/3) (by norm_num) ga) (scale (1/3) (by norm_num) gb)
    (dscale (1/3) (by norm_num) dg)
  have Q := sqstep (scale (1/5) (by norm_num) qa) (scale (1/5) (by norm_num) qb)
    (dscale (1/5) (by norm_num) dq)
  have va : |(C 1-s).eval a| ≤ 1 := by
    rw [eval_sub,eval_C,abs_le]; constructor <;> linarith [sa.1,sa.2]
  have d1 : |δ (C 1-s) a b| ≤ 1/225 := by rw [dsub,dc,ds]; norm_num
  have vsq {p : ℝ[X]} {x v : ℝ} (h : |p.eval x| ≤ v) :
      |(p^2).eval x| ≤ v*v := by rw [eval_pow,sq]; exact mb h h
  have h1 := step va (vsq (scale (1/3) (by norm_num) gb)) d1 G
  have h2 := mb va (vsq (scale (1/3) (by norm_num) ga))
  rw [← eval_mul] at h2
  exact (step h2 (vsq (scale (1/5) (by norm_num) qb)) h1 Q).trans (by norm_num)

lemma block_bounds {l a b : ℝ} (hl : 1/4 ≤ l)
    (ha : a ∈ Set.Icc (0:ℝ) 225) (hb : b ∈ Set.Icc (0:ℝ) 225) :
    |(block l).eval a| ≤ 1 ∧ |δ (block l) a b| ≤ 7300 := by
  obtain ⟨_,_,_,_,_,fa,xa⟩ := vals ha
  have fb := (vals hb).2.2.2.2.2.1
  have hp : 0 < l := by linarith
  have hn := inv_nonneg.mpr hp.le
  have hu : l⁻¹ ≤ 4 := by rw [inv_le_iff_one_le_mul₀ hp]; linarith
  constructor
  · rw [block,eval_mul,eval_sub,eval_C,eval_mul,eval_C,eval_X,abs_le]
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu ha.1) fa.1
    constructor <;> linarith [fa.1,fa.2,mul_nonneg (mul_nonneg hn ha.1) fa.1]
  · have v : |(C 1-C l⁻¹*X).eval a| ≤ 901 := by
      rw [eval_sub,eval_C,eval_mul,eval_C,eval_X,abs_le]
      constructor <;> nlinarith [ha.1,ha.2]
    have d : |δ (C 1-C l⁻¹*X) a b| ≤ 4 := by
      rw [dsub,dc,dmul,dx,dc,eval_C,abs_le]; constructor <;> linarith
    exact (step v (unit fb) d (fdiff ha hb)).trans (by norm_num)

theorem filter_exists {n : ℕ} (l : Fin n → ℝ) (hl : ∀ i, 1/4 ≤ l i) :
    ∃ p : ℝ[X], p.natDegree ≤ 30*n ∧ p.eval 0 = 1 ∧ (∀ i, p.eval (l i) = 0) ∧
      ∀ a b, a ∈ Set.Icc (0:ℝ) 225 → b ∈ Set.Icc (0:ℝ) 225 →
        |p.eval a| ≤ 1 ∧ |δ p a b| ≤ 7300*n := by
  let f := fun i => block (l i)
  refine ⟨∏ i, f i, ?_, ?_, ?_, ?_⟩
  · apply (natDegree_prod_le _ f).trans
    apply (Finset.sum_le_sum (fun i _ => bdeg (l i))).trans
    simp [mul_comm]
  · rw [eval_prod]
    apply Finset.prod_eq_one
    intro i _
    norm_num [f, block, filt, q, z, g, y, s]
  · intro i
    rw [eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have h : 0 < l i := by linarith [hl i]
    simp [f,block,inv_mul_cancel₀ h.ne']
  · intro a b ha hb
    suffices h : ∀ t : Finset (Fin n), |(∏ i ∈ t, f i).eval a| ≤ 1 ∧
        |δ (∏ i ∈ t, f i) a b| ≤ 7300*t.card by simpa using h Finset.univ
    intro t
    induction t using Finset.induction_on with
    | empty =>
      have h := dc 1 a b
      simpa using h
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (f i)]
      obtain ⟨va,da⟩ := block_bounds (hl i) ha hb
      have vb := (block_bounds (hl i) hb ha).1
      constructor
      · rw [eval_mul]; exact (mb ih.1 va).trans (by norm_num)
      · exact (step ih.1 vb ih.2 da).trans (by push_cast; linarith)

end IE43.Cutoff
