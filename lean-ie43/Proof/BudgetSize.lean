/- Authors: Nima Sahraneshinsamani -/
import Proof.Kernels

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

def noise (ε γ : ℝ) := ε+30000*γ
def drift (v z w : Vec n) := dot (sub z v) w
structure Model (M : Mat n) (ε γ u : ℝ) : Prop where
  spec : hasSpectralBounds M (1/4) 105
  he : 0 ≤ ε
  hu : 0 < u
  hg : u ≤ γ
  small : noise ε γ ≤ 1/50000000

lemma Model.bounds (h : Model M ε γ u) :
    0 < γ ∧ γ ≤ 1/10^12 ∧ 0 < noise ε γ ∧ ε ≤ 1/50000000 := by
  have a := h.small
  unfold noise at *
  have b := h.he
  have d := h.hu.trans_le h.hg
  exact ⟨d,by linarith,by linarith,by linarith⟩

lemma ab {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x+y| ≤ a+b :=
  (abs_add_le _ _).trans (add_le_add h k)
lemma sb {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x-y| ≤ a+b :=
  (abs_sub _ _).trans (add_le_add h k)
lemma mb {x y a b : ℝ} (h : |x| ≤ a) (k : |y| ≤ b) : |x*y| ≤ a*b :=
  (abs_mul x y).trans_le (mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h))
lemma db {x y : Vec n} {a b : ℝ} (h : norm x ≤ a) (k : norm y ≤ b) :
    |dot x y| ≤ a*b := (abs_dot_le _ _).trans
      (mul_le_mul h k (Proof.norm_nonneg _) ((Proof.norm_nonneg _).trans h))
lemma sqM (hs : hasSpectralBounds M (1/4) 105) (z : Vec n) :
    norm (matVec M z)^2 ≤ 105*dot z (matVec M z) := by
  have h := spectral_coords hs.2.2.1 z
  rw [norm_sq,h.2.2,h.2.1,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨l,r⟩ := eigenvalue_bounds hs i
  rw [mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  nlinarith only [l,r]

structure Shape (v z w h q : Vec n) (ε : ℝ) : Prop where
  unit : norm v = 1
  zl : 9/10 ≤ norm z
  zu : norm z ≤ 25
  wu : norm w ≤ 125
  wh : norm w^2 ≤ 105*dot z w
  prod : norm h ≤ ε*norm z
  qu : norm q ≤ 126
  qz : norm q ≤ 106*norm z
  pl : 249/1000*norm z^2 ≤ dot z q
  pu : dot z q ≤ 134

variable {v z w h q : Vec n}
lemma shape (H : Model M ε γ u) (hv : norm v = 1) (hw : w = matVec M z)
    (hq : q = add w h) (he : norm h ≤ ε*norm z)
    (hx : |dot v z - 1| ≤ 1/1000) (hj : |drift v z w| ≤ 8) : Shape v z w h q ε := by
  have zl : 9/10 ≤ norm z := by
    have d := abs_dot_le v z
    rw [hv] at d
    linarith [(abs_le.mp hx).1,le_abs_self (dot v z)]
  have wh : norm w^2 ≤ 105*dot z w := by rw [hw]; exact sqM H.spec z
  have up : dot z w ≤ norm w+8 := by
    rw [drift,dot_sub_left] at hj
    have d := abs_dot_le v w
    rw [hv] at d
    linarith [(abs_le.mp hj).2,le_abs_self (dot v w)]
  have wu : norm w ≤ 125 := by nlinarith only [wh,up]
  have low : 1/4*norm z^2 ≤ dot z w := by rw [hw,norm_sq]; exact (H.spec.2.2.2 _).1
  have zu : norm z ≤ 25 := by nlinarith only [low,up,wu]
  have eh := he.trans (mul_le_mul H.bounds.2.2.2 zu (Proof.norm_nonneg _) (by norm_num))
  have dh := (abs_dot_le z h).trans (mul_le_mul_of_nonneg_left he (Proof.norm_nonneg _))
  have hh := mul_le_mul_of_nonneg_right H.bounds.2.2.2 (sq_nonneg (norm z))
  refine ⟨hv,zl,zu,wu,wh,he,?_,?_,?_,?_⟩
  · rw [hq]; linarith only [Proof.norm_add_le w h,wu,eh]
  · have hm : norm w ≤ 105*norm z := by rw [hw]; exact norm_matVec_le H.spec _
    rw [hq]; linarith only [Proof.norm_add_le w h,hm,eh,zl]
  · rw [hq,dot_add_right]
    linarith only [low,(abs_le.mp dh).1,hh,sq_nonneg (norm z)]
  · rw [hq,dot_add_right]
    linarith only [up,wu,(abs_le.mp (db zu eh)).2]

structure Size (z q : Vec n) (a : ℝ) : Prop where
  lo : 1/150 ≤ a
  hi : a ≤ 6
  az : a*norm z ≤ 5
  aq : a*norm q ≤ 26
  azq : a*norm z*norm q ≤ 22

lemma size {a : ℝ} (H : Model M ε γ u) (S : Shape v z w h q ε) (hq : q = add w h)
    (ha : |a*dot z q-1| ≤ 600*γ) : Size z q a := by
  have zl := S.zl
  have zu := S.zu
  have gp := H.bounds.2.1
  have pl : 1/5 ≤ dot z q := by nlinarith only [S.pl,zl]
  obtain ⟨lo,hi⟩ := abs_le.mp ha
  have ap : 0 < a := by
    by_contra! h
    linarith only [lo,gp,mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ dot z q by linarith)]
  have al : 1/150 ≤ a := by linarith only [lo,gp,mul_le_mul_of_nonneg_left S.pu ap.le]
  have au : a ≤ 6 := by linarith only [hi,gp,mul_le_mul_of_nonneg_left pl ap.le]
  have az2 : a*norm z^2 ≤ 41/10 := by linarith only [hi,gp,mul_le_mul_of_nonneg_left S.pl ap.le]
  have az : a*norm z ≤ 5 := by
    linarith only [az2,mul_le_mul_of_nonneg_left zl (mul_nonneg ap.le (Proof.norm_nonneg z))]
  have eh := S.prod.trans (mul_le_mul H.bounds.2.2.2 zu (Proof.norm_nonneg _) (by norm_num))
  have aw : a*norm w^2 ≤ 106 := by
    rw [hq,dot_add_right] at hi
    linarith only [hi,gp,mul_le_mul_of_nonneg_left S.wh ap.le,
      mul_le_mul_of_nonneg_left (abs_le.mp (db zu eh)).1 ap.le,au]
  have aq2 : a*norm q^2 ≤ 110 := by
    have hd : norm q - norm w ≤ 25/50000000 := by
      linarith only [show norm q ≤ norm w+norm h by rw [hq]; exact Proof.norm_add_le _ _,eh]
    have hu : norm q+norm w ≤ 251 := by linarith only [S.qu,S.wu]
    have hh := mul_le_mul hd hu (add_nonneg (Proof.norm_nonneg _) (Proof.norm_nonneg _)) (by norm_num)
    linarith only [aw,mul_le_mul_of_nonneg_left hh ap.le,au]
  refine ⟨al,au,az,?_,?_⟩
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow]
    linarith only [mul_le_mul au aq2 (mul_nonneg ap.le (sq_nonneg _)) (by norm_num)]
  · apply le_of_sq_le_sq _ (by norm_num)
    linarith only [mul_le_mul az2 aq2 (mul_nonneg ap.le (sq_nonneg _)) (by norm_num)]

lemma divRound {r d y : ℝ} (hg : 0 < γ) (hu : γ ≤ 1/10^12)
    (hr : |r| ≤ γ) (hd : |d| ≤ γ) (hy : |y| ≤ 500*γ) :
    0 < 1+y ∧ |(1+r)*(1+d)/(1+y)-1| ≤ 600*γ := by
  have hp : 99/100 ≤ 1+y := by linarith [(abs_le.mp hy).1]
  have h : 0 < 1+y := by linarith
  refine ⟨h,?_⟩
  rw [div_sub_one (ne_of_gt h),abs_div,abs_of_pos h,div_le_iff₀ h]
  have hrd := mb hr hd
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hd).1,
    (abs_le.mp hd).2,(abs_le.mp hy).1,(abs_le.mp hy).2,(abs_le.mp hrd).1,
    (abs_le.mp hrd).2,mul_le_mul_of_nonneg_right hp hg.le,
    mul_le_mul_of_nonneg_right hu hg.le,hg]

variable (tr : FPCGTrace M c ε γ u) (i : ℕ)
def hh := un tr i (tr.dq i)
def qq := un tr i (tr.q i)
def drn := un tr i (tr.dr i)
def rr := un tr i (tr.r (i+1))
def ortho := dot (rv tr i) (pv tr i)-1
def cj := drift (rv tr i) (pv tr i) (mv tr i)
def guards := dot (tr.p i) (tr.q i)+tr.Delta_sigma i ≠ 0 ∧
  normSq (tr.r i)*(1+tr.theta_rho i) ≠ 0

lemma unit (hp : 0 < sn tr i) : norm (rv tr i) = 1 := by
  rw [rv,un,Proof.norm_smul,abs_of_pos (inv_pos.mpr hp)]
  exact inv_mul_cancel₀ hp.ne'

lemma qeq : qq tr i = add (mv tr i) (hh tr i) := by
  unfold qq mv hh pv un
  rw [tr.q_def,matVec_smul]
  ext k; simp [add,smul,mul_add]

lemma normalized (hp : 0 < sn tr i) (x : Vec n) :
    norm x = sn tr i*norm (un tr i x) := by
  rw [un,Proof.norm_smul,abs_of_pos (inv_pos.mpr hp),← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]

lemma getShape (H : Model M ε γ u) (hp : 0 < sn tr i)
    (hx : |ortho tr i| ≤ 1/1000) (hj : |cj tr i| ≤ 8) :
    Shape (rv tr i) (pv tr i) (mv tr i) (hh tr i) (qq tr i) ε := by
  apply shape H (unit tr i hp) rfl (qeq tr i) _ hx hj
  have e := tr.dq_bound i
  rw [normalized tr i hp (tr.dq i),normalized tr i hp (tr.p i),mul_left_comm ε] at e
  exact le_of_mul_le_mul_left e hp

lemma curvature (H : Model M ε γ u) (hp : 0 < sn tr i)
    (S : Shape (rv tr i) (pv tr i) (mv tr i) (hh tr i) (qq tr i) ε) :
    guards tr i ∧ |tr.alpha i * dot (pv tr i) (qq tr i)-1| ≤ 600*γ := by
  let P := dot (pv tr i) (qq tr i)
  let s := sn tr i
  let D := dot (tr.p i) (tr.q i)
  have he : D = s^2*P := by
    unfold P pv qq un D s
    rw [dot_smul_left,dot_smul_right]
    field_simp
  have pos : 0 < P := by unfold P; nlinarith only [S.pl,S.zl]
  have hs : 0 < s := hp
  have pd : 0 < D := by rw [he]; positivity
  have hy : |tr.Delta_sigma i/D| ≤ 500*γ := by
    have e := tr.Delta_sigma_bound i
    rw [normalized tr i hp (tr.p i),normalized tr i hp (tr.q i)] at e
    rw [abs_div,abs_of_pos pd,div_le_iff₀ pd,he]
    apply e.trans
    have z : norm (pv tr i)*norm (qq tr i) ≤ 500*P := by
      unfold P
      linarith only [mul_le_mul_of_nonneg_left S.qz (Proof.norm_nonneg (pv tr i)),S.pl,
        sq_nonneg (norm (pv tr i))]
    change γ*(s*norm (pv tr i))*(s*norm (qq tr i)) ≤ _
    linarith only [mul_le_mul_of_nonneg_left z (mul_nonneg H.bounds.1.le (sq_nonneg s))]
  obtain ⟨h1,h2⟩ := divRound H.bounds.1 H.bounds.2.1 (tr.theta_rho_bound i)
    ((tr.theta_alpha_bound i).trans H.hg) hy
  have den : D + tr.Delta_sigma i ≠ 0 := by
    rw [show D+tr.Delta_sigma i = D*(1+tr.Delta_sigma i/D) by field_simp]
    positivity
  have rho : 0 < 1+tr.theta_rho i := by
    linarith only [(abs_le.mp (tr.theta_rho_bound i)).1,H.bounds.2.1]
  refine ⟨⟨den,?_⟩,?_⟩
  · rw [← norm_sq]
    exact mul_ne_zero (pow_ne_zero _ hp.ne') rho.ne'
  · have eq : tr.alpha i * P =
        (1+tr.theta_rho i)*(1+tr.theta_alpha i)/(1+tr.Delta_sigma i/D) := by
      rw [tr.alpha_def,← norm_sq]
      change s^2*(1+tr.theta_rho i)/(D+tr.Delta_sigma i)*(1+tr.theta_alpha i)*P = _
      field_simp
      rw [he]
      ring
    change |tr.alpha i*P-1| ≤ _
    rw [eq]; exact h2

lemma betaRound (H : Model M ε γ u) :
    |deltaBeta tr i| ≤ 4*γ := by
  have a := tr.theta_rho_bound i
  have b := tr.theta_rho_bound (i+1)
  have c := (tr.theta_beta_bound i).trans H.hg
  have h : 99/100 ≤ 1+tr.theta_rho i := by linarith [(abs_le.mp a).1,H.bounds.2.1]
  rw [deltaBeta,abs_div,abs_of_pos (by linarith : 0 < 1+tr.theta_rho i),
    div_le_iff₀ (by linarith : 0 < 1+tr.theta_rho i)]
  apply (sb (ab (ab b c) (mb b c)) a).trans
  linarith only [mul_le_mul_of_nonneg_right h H.bounds.1.le,H.bounds.1,
    mul_le_mul_of_nonneg_right H.bounds.2.1 H.bounds.1.le]
end IE43.LinearBudget
