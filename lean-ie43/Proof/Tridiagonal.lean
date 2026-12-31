/- Authors: Nima Sahraneshinsamani -/
import Proof.Commutator

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 1500000
variable {n D : ℕ}

def diagT (D : ℕ) (d t : ℕ → ℝ) (i : ℕ) :=
  (if i < D then d i else 0) + (if i = 0 then 0 else d (i-1)*t (i-1)^2)

def tri (D : ℕ) (d t : ℕ → ℝ) : Mat (D+1) :=
  Matrix.of fun i j =>
    (if i = j then diagT D d t i.val else 0) -
    (if i.val+1 = j.val then d i.val*t i.val else 0) -
    (if j.val+1 = i.val then d j.val*t j.val else 0)

def act (D : ℕ) (d t x : ℕ → ℝ) (i : ℕ) :=
  diagT D d t i*x i -
    (if i < D then d i*t i*x (i+1) else 0) -
    (if i = 0 then 0 else d (i-1)*t (i-1)*x (i-1))

lemma tri_sym (D : ℕ) (d t : ℕ → ℝ) : isSymm (tri D d t) := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp [tri,h,Ne.symm h]; ring

lemma tri_band (D : ℕ) (d t : ℕ → ℝ) (i j : Fin (D+1)) (h : j.val+1 < i.val) :
    tri D d t i j = 0 := by
  simp [tri, show i ≠ j by omega, show i.val+1 ≠ j.val by omega,
    show j.val+1 ≠ i.val by omega]

lemma tri_action (D : ℕ) (d t x : ℕ → ℝ) (i : Fin (D+1)) :
    matVec (tri D d t) (fun j => x j.val) i = act D d t x i.val := by
  simp only [matVec,tri,of_apply,sub_mul,ite_mul,zero_mul,Finset.sum_sub_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,act]
  congr 1
  · congr 1
    by_cases h : i.val < D
    · let k : Fin (D+1) := ⟨i.val+1,by omega⟩
      rw [Finset.sum_eq_single k]
      · simp [k,h]
      · intro j _ hj
        simp [show i.val+1 ≠ j.val by intro eq; apply hj; apply Fin.ext; simp only [k]; omega]
      · simp
    · simp [h,show ∀ j : Fin (D+1), i.val+1 ≠ j.val by intro j; omega]
  · by_cases h : i.val = 0
    · simp [h]
    · let k : Fin (D+1) := ⟨i.val-1,by omega⟩
      rw [Finset.sum_eq_single k]
      · simp [k,h,show i.val-1+1 = i.val by omega]
      · intro j _ hj
        simp [show j.val+1 ≠ i.val by intro eq; apply hj; apply Fin.ext; simp only [k]; omega]
      · simp

lemma shift_sums (D : ℕ) (f g : ℕ → ℝ) :
    ∑ i ∈ Finset.range (D+1), ((if i < D then f i else 0) +
      (if i = 0 then 0 else g (i-1))) = ∑ i ∈ Finset.range D, (f i+g i) := by
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_range_succ,
    Finset.sum_range_succ' (fun i => if i = 0 then 0 else g (i-1))]
  simp [Finset.sum_congr rfl (show ∀ i ∈ Finset.range D,
    (if i < D then f i else 0) = f i from fun i hi => by simp [Finset.mem_range.mp hi])]

lemma tri_box (D : ℕ) (d t : ℕ → ℝ) (hd : ∀ i < D, 0 ≤ d i)
    (hu : ∀ i ≤ D, diagT D d t i ≤ 112) (w : Vec (D+1)) :
    0 ≤ dot w (matVec (tri D d t) w) ∧ dot w (matVec (tri D d t) w) ≤ 225*normSq w := by
  let x (i : ℕ) := if h : i < D+1 then w ⟨i,h⟩ else 0
  have hx : w = fun i => x i.val := by funext i; unfold x; split <;> first | rfl | omega
  have h1 : dot w (matVec (tri D d t) w) =
      ∑ i ∈ Finset.range D, d i*(x i-t i*x (i+1))^2 := by
    rw [hx,dot]
    simp only [tri_action]
    rw [Fin.sum_univ_eq_sum_range (fun i => x i*act D d t x i)]
    let f := fun i => d i*x i*(x i-t i*x (i+1))
    let g := fun i => -d i*t i*x (i+1)*(x i-t i*x (i+1))
    trans ∑ i ∈ Finset.range D, (f i+g i)
    · rw [← shift_sums]
      apply Finset.sum_congr rfl
      intro i _
      unfold act diagT f g
      cases i with
      | zero => simp; split_ifs <;> ring
      | succ i => simp; split_ifs <;> ring
    · apply Finset.sum_congr rfl
      intro i _
      unfold f g
      ring
  have h2 : (∑ i ∈ Finset.range (D+1), diagT D d t i*x i^2) =
      ∑ i ∈ Finset.range D, (d i*x i^2+d i*(t i*x (i+1))^2) := by
    rw [← shift_sums D (fun i => d i*x i^2) (fun i => d i*(t i*x (i+1))^2)]
    apply Finset.sum_congr rfl
    intro i _
    unfold diagT
    cases i
    all_goals simp
    all_goals split_ifs
    all_goals ring
  rw [h1]
  constructor
  · exact Finset.sum_nonneg fun i hi => mul_nonneg (hd i (Finset.mem_range.mp hi)) (sq_nonneg _)
  · calc
      _ ≤ 2 * ∑ i ∈ Finset.range D, (d i*x i^2+d i*(t i*x (i+1))^2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        linarith only [mul_nonneg (hd i (Finset.mem_range.mp hi)) (sq_nonneg (x i+t i*x (i+1)))]
      _ ≤ _ := by
        rw [← h2,hx,normSq,Fin.sum_univ_eq_sum_range (fun i => x i^2),Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i hi
        have h := hu i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
        linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (x i)),sq_nonneg (x i)]

def stencil (D : ℕ) (d t : ℕ → ℝ) (v : ℕ → Vec n) (i : ℕ) : Vec n :=
  fun k => act D d t (fun j => v j k) i

def columns (D : ℕ) (v : ℕ → Vec n) : Rect n (D+1) :=
  Matrix.of fun k j => v j.val k

lemma stencil_col (M : Mat n) (D : ℕ) (d t : ℕ → ℝ) (v : ℕ → Vec n) (i : Fin (D+1)) :
    ((M*columns D v-columns D v*tri D d t)ᵀ i) =
      sub (matVec M (v i.val)) (stencil D d t v i.val) := by
  ext k
  simp only [transpose_apply,Matrix.sub_apply,Matrix.mul_apply,columns,of_apply,sub,stencil]
  congr 1
  rw [← tri_action]
  apply Finset.sum_congr rfl
  intro j _
  rw [tri_sym D d t j i,mul_comm]

lemma tri_kernel {s d t : ℕ → ℝ} (pos : ∀ i ≤ D, 0 < s i)
    (ratio : ∀ i < D, t i = s (i+1)/s i) :
    tri D d t *ᵥ (fun j => s 0/s j.val) = 0 := by
  ext i
  change matVec (tri D d t) (fun j => s 0/s j.val) i = 0
  rw [tri_action D d t (fun j => s 0/s j)]
  have he (k : ℕ) (hk : k < D) : t k*(s 0/s (k+1)) = s 0/s k := by
    rw [ratio k hk]
    field_simp [(pos k hk.le).ne',(pos (k+1) hk).ne']
  have hi := Nat.le_of_lt_succ i.isLt
  unfold act diagT
  split_ifs with h g
  · linear_combination -(d i.val)*he i.val h
  · have hh := he (i.val-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    linear_combination -(d i.val)*he i.val h + d (i.val-1)*t (i.val-1)*hh
  · ring
  · have hh := he (i.val-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    linear_combination d (i.val-1)*t (i.val-1)*hh

def scaleErr (n : ℕ) (τ : ℝ) := (height n:ℝ)^2*τ

structure StencilData (M : Mat n) (r : ℕ → Vec n) (τ : ℝ) where
  d : ℕ → ℝ
  t : ℕ → ℝ
  v : ℕ → Vec n
  w : ℕ → Vec n
  positive : ∀ i ≤ 30*n, 0 < norm (r i)
  ratio : ∀ i < 30*n, t i = norm (r (i+1))/norm (r i)
  weights : ∀ i < 30*n, 0 ≤ d i ∧ 0 ≤ t i ∧ t i ≤ 21
  unit : ∀ i ≤ 30*n, norm (v i) = 1
  init : w 0 = matVec M (v 0)
  first : ∀ i < 30*n, norm (sub (w i) (smul (d i) (sub (v i) (smul (t i) (v (i+1)))))) ≤
    10^9*scaleErr n τ
  second : ∀ i < 30*n, norm (sub (matVec M (v (i+1))) (sub (w (i+1)) (smul (t i) (w i)))) ≤
    10^9*scaleErr n τ
  adj : ∀ i < 30*n, |d i*t i*dot (v i) (v (i+1))| ≤ 10^17*scaleErr n τ
  terminal : -1 ≤ dot (v (30*n)) (w (30*n))

variable {M : Mat n} {r : ℕ → Vec n} {τ : ℝ}
def tailTerm (A : StencilData M r τ) (i : ℕ) :=
  if i < 30*n then (0 : Vec n) else A.w i

lemma stencil_error (A : StencilData M r τ) (ht : 0 ≤ τ) (i : ℕ) (hi : i ≤ 30*n) :
    norm (sub (sub (matVec M (A.v i)) (stencil (30*n) A.d A.t A.v i)) (tailTerm A i)) ≤
      10^17*scaleErr n τ := by
  let f (k : ℕ) := sub (A.w k) (smul (A.d k) (sub (A.v k) (smul (A.t k) (A.v (k+1)))))
  let g (k : ℕ) := sub (matVec M (A.v (k+1))) (sub (A.w (k+1)) (smul (A.t k) (A.w k)))
  have hp : 0 ≤ scaleErr n τ := by unfold scaleErr; positivity
  have hf (k : ℕ) (_hk : k ≤ 30*n) :
      norm (if k < 30*n then f k else (0 : Vec n)) ≤ 10^9*scaleErr n τ := by
    split
    · exact A.first k ‹_›
    · rw [(norm_eq_zero_iff _).mpr rfl]; positivity
  cases i with
  | zero =>
    have e : sub (sub (matVec M (A.v 0)) (stencil (30*n) A.d A.t A.v 0)) (tailTerm A 0) =
        if 0 < 30*n then f 0 else 0 := by
      rw [← A.init]
      ext k
      simp only [f,tailTerm,stencil,act,diagT,sub]
      split_ifs
      all_goals simp [smul,sub]
      all_goals ring
    rw [e]; linarith only [hf 0 hi,hp]
  | succ i =>
    have e : sub (sub (matVec M (A.v (i+1))) (stencil (30*n) A.d A.t A.v (i+1))) (tailTerm A (i+1)) =
        add (sub (g i) (smul (A.t i) (f i))) (if i+1 < 30*n then f (i+1) else 0) := by
      ext k
      simp only [tailTerm,stencil,act,diagT,Nat.succ_ne_zero,Nat.add_sub_cancel,
        ↓reduceIte,g,f,smul,sub,add]
      split_ifs <;> simp [smul,sub] <;> ring
    rw [e]
    apply (Proof.norm_add_le _ _).trans
    apply (add_le_add (Proof.norm_sub_le _ _) (hf (i+1) hi)).trans
    obtain ⟨_,hn,hu⟩ := A.weights i hi
    rw [Proof.norm_smul,abs_of_nonneg hn]
    have hb : norm (f i) ≤ 10^9*scaleErr n τ := A.first i hi
    have hg : norm (g i) ≤ 10^9*scaleErr n τ := A.second i hi
    linarith only [hg,mul_le_mul hu hb (Proof.norm_nonneg _) (by norm_num),hp]

lemma diagonal_bound (A : StencilData M r τ) (hs : hasSpectralBounds M (1/4) 105)
    (ht : 0 ≤ τ) (hsmall : scaleErr n τ ≤ 1/10^24)
    (i : ℕ) (hi : i ≤ 30*n) : diagT (30*n) A.d A.t i ≤ 112 := by
  let v := A.v i
  have hv : norm v = 1 := A.unit i hi
  have hv2 : normSq v = 1 := by rw [← norm_sq,hv]; norm_num
  have hvv : dot v v = 1 := by rw [dot_self,hv2]
  have hM := (hs.2.2.2 v).2
  rw [hv2] at hM
  have ht' : -1 ≤ dot v (tailTerm A i) := by
    by_cases h : i < 30*n
    · simp [tailTerm,h,dot]
    · have h' : i = 30*n := by omega
      simp [tailTerm,v,h']
      exact A.terminal
  have h := (neg_le_abs _).trans ((abs_dot_le v _).trans
    (mul_le_mul_of_nonneg_left (stencil_error A ht i hi) (Proof.norm_nonneg _)))
  rw [hv,dot_sub_right,dot_sub_right] at h
  have st : stencil (30*n) A.d A.t A.v i =
      sub (sub (smul (diagT (30*n) A.d A.t i) v)
        (if i < 30*n then smul (A.d i*A.t i) (A.v (i+1)) else 0))
        (if i = 0 then 0 else smul (A.d (i-1)*A.t (i-1)) (A.v (i-1))) := by
    ext k
    unfold stencil act
    split_ifs <;> rfl
  rw [st,dot_sub_right,dot_sub_right,dot_smul_right,hvv] at h
  have hf : dot v (if i < 30*n then smul (A.d i*A.t i) (A.v (i+1)) else 0) ≤ 1 := by
    split
    · rw [dot_smul_right]
      exact (le_abs_self _).trans ((A.adj i ‹_›).trans (by linarith))
    · simp [dot]
  have hb : dot v (if i = 0 then 0 else smul (A.d (i-1)*A.t (i-1)) (A.v (i-1))) ≤ 1 := by
    split
    · simp [dot]
    · rw [dot_smul_right,dot_comm]
      have h' := A.adj (i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h'
      exact (le_abs_self _).trans (h'.trans (by linarith))
  linarith only [h,hf,hb,hM,ht',hsmall]

def StencilData.localData (A : StencilData M r τ) (hs : hasSpectralBounds M (1/4) 105)
    (ht : 0 ≤ τ) (hsmall : scaleErr n τ ≤ 1/10^24) : LocalData M r τ := by
  refine ⟨tri (30*n) A.d A.t,columns (30*n) A.v,tri_sym _ _ _,tri_band _ _ _,
    tri_box _ _ _ (fun i hi => (A.weights i hi).1) (diagonal_bound A hs ht hsmall),
    tri_kernel (s := fun i => norm (r i)) A.positive A.ratio,
    fun i => A.unit i.val (Nat.le_of_lt_succ i.isLt),?_,?_⟩
  · unfold height
    intro i j hij
    have e : tri (30*n) A.d A.t i j = -(A.d i.val*A.t i.val) := by
      simp [tri,hij,show i ≠ j by omega,show j.val+1 ≠ i.val by omega]
    rw [e,neg_mul,abs_neg,mul_assoc (10^17:ℝ)]
    change |A.d i.val*A.t i.val*dot (A.v i.val) (A.v j.val)| ≤ _
    rw [← hij]
    exact A.adj i.val (by have := j.isLt; omega)
  · unfold height
    intro j hj
    have h := stencil_error A ht j.val hj.le
    simp only [tailTerm,hj,↓reduceIte,show ∀ x : Vec n, sub x 0 = x by intro x; ext; simp [sub]] at h
    rw [stencil_col,mul_assoc (10^17:ℝ)]
    exact h

end IE43.Cutoff
