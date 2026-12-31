/- Authors: Nima Sahraneshinsamani -/
import Proof.Coordinates

noncomputable section
namespace IE43.Cutoff
open Matrix Proof
set_option maxHeartbeats 1500000
variable {n H : ℕ}

def upper (V : Rect n H) : Mat H :=
  Matrix.of fun i j => if i < j then (Vᵀ*V) i j else 0

lemma upper_gram {V : Rect n H} (hv : ∀ i, norm (Vᵀ i) = 1) :
    Vᵀ * V = 1 + upper V + (upper V)ᵀ := by
  ext i j
  have he : (Vᵀ * V)ᵀ = Vᵀ * V := by rw [transpose_mul,transpose_transpose]
  rcases lt_trichotomy i j with hij | hij | hij
  · simp [upper,one_apply,hij,hij.ne,not_lt_of_ge hij.le]
  · subst j
    have e : (Vᵀ*V) i i = 1 := by
      change dot (Vᵀ i) (Vᵀ i) = _
      rw [dot_self,← norm_sq,hv]; norm_num
    simp [upper,one_apply,e]
  · have e : (Vᵀ * V) j i = (Vᵀ * V) i j := congrArg (fun A : Mat H => A i j) he
    simp [upper,one_apply,hij,hij.ne',not_lt_of_ge hij.le,e]

lemma upper_zero (V : Rect n H) {o : Fin H} (ho : o.val = 0) : upper V *ᵥ Pi.single o 1 = 0 := by
  ext i
  have h : ¬ i < o := by omega
  change (upper V i) ⬝ᵥ Pi.single o 1 = 0
  rw [dotProduct_single]
  simp [upper,h]

lemma skew_identity {M : Mat n} {T : Mat H} (hm : isSymm M) (ht : isSymm T)
    (V : Rect n H) (U : Mat H) (hg : Vᵀ * V = 1+U+Uᵀ) :
    T*U-U*T-(T*U-U*T)ᵀ = Vᵀ*(M*V-V*T) - (M*V-V*T)ᵀ*V := by
  have hM : Mᵀ = M := by ext i j; exact hm j i
  have hT : Tᵀ = T := by ext i j; exact ht j i
  rw [transpose_sub,transpose_mul,transpose_mul,transpose_sub,transpose_mul,transpose_mul,hM,hT,
      Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc Vᵀ M,← Matrix.mul_assoc Vᵀ V,
      Matrix.mul_assoc T Vᵀ,hg]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.one_mul,Matrix.mul_one]
  abel

lemma comm_below {T : Mat H}
    (band : ∀ i j : Fin H, j.val+1 < i.val → T i j = 0)
    (V : Rect n H) {i j : Fin H} (h : j < i) :
    (T*upper V-upper V*T) i j = 0 := by
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro k _
  have a : T i k * upper V k j = 0 := by
    by_cases hk : k < j
    · rw [band i k (by omega),zero_mul]
    · simp [upper,hk]
  have b : upper V i k * T k j = 0 := by
    by_cases hk : i < k
    · rw [band k j (by omega),mul_zero]
    · simp [upper,hk]
  exact a.trans b.symm

lemma single_sum_bound {f : Fin H → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ j, |f j| ≤ a) (hu : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    |∑ i, f i| ≤ a := by
  by_cases he : ∃ i, f i ≠ 0
  · obtain ⟨i,hi⟩ := he
    rw [Finset.sum_eq_single i]
    · exact hf i
    · exact fun j _ hj => by_contra fun h => hj (hu j i h hi)
    · simp
  · push Not at he
    simpa [he] using ha

lemma comm_diag {T : Mat H} (ht : isSymm T)
    (band : ∀ i j : Fin H, j.val+1 < i.val → T i j = 0)
    (V : Rect n H) {a : ℝ} (ha : 0 ≤ a)
    (adj : ∀ i j : Fin H, i.val+1 = j.val → |T i j * (Vᵀ*V) i j| ≤ a)
    (i : Fin H) : |(T*upper V-upper V*T) i i| ≤ a+a := by
  have hl (j : Fin H) (h : j.val+1 ≠ i.val) : T i j * upper V j i = 0 := by
    by_cases hj : j < i
    · rw [band i j (by omega),zero_mul]
    · simp [upper,hj]
  have hr (j : Fin H) (h : i.val+1 ≠ j.val) : upper V i j * T j i = 0 := by
    by_cases hj : i < j
    · rw [band j i (by omega),mul_zero]
    · simp [upper,hj]
  rw [Matrix.sub_apply,Matrix.mul_apply,Matrix.mul_apply]
  apply (abs_sub _ _).trans
  apply add_le_add
  · apply single_sum_bound ha
    · intro j
      by_cases hj : j.val+1 = i.val
      · rw [ht i j]; simpa [upper,show j < i by omega] using adj j i hj
      · rw [hl j hj,abs_zero]; exact ha
    · intro j k hj hk
      have := mt (hl j) hj
      have := mt (hl k) hk
      omega
  · apply single_sum_bound ha
    · intro j
      by_cases hj : i.val+1 = j.val
      · rw [ht j i,mul_comm]; simpa [upper,show i < j by omega] using adj i j hj
      · rw [hr j hj,abs_zero]; exact ha
    · intro j k hj hk
      have := mt (hr j) hj
      have := mt (hr k) hk
      omega

lemma projected_defects {M : Mat n} {T : Mat H} (hm : isSymm M) (ht : isSymm T)
    (band : ∀ i j : Fin H, j.val+1 < i.val → T i j = 0)
    (V : Rect n H) (hv : ∀ i, norm (Vᵀ i) = 1) (d : Fin H) {a : ℝ} (ha : 0 ≤ a)
    (adj : ∀ i j : Fin H, i.val+1 = j.val → |T i j * (Vᵀ*V) i j| ≤ a)
    (err : ∀ j, j ≠ d → norm ((M*V-V*T)ᵀ j) ≤ a) (last : ∀ i, i ≤ d) :
    ∑ i, normSq (dropCol (M*V-V*T) d i) ≤ (2*a*H)^2 ∧
    ∑ i, normSq (dropCol (T*upper V-upper V*T) d i) ≤ (2*a*H)^2 := by
  let E := M*V-V*T
  let F := T*upper V-upper V*T
  have b : ∀ i j, |dropCol F d i j| ≤ 2*a := by
    intro i j
    by_cases hj : j = d
    · simp [dropCol,hj,ha]
    simp only [dropCol,of_apply,hj,↓reduceIte]
    rcases lt_trichotomy i j with hij | hij | hij
    · have hi : i ≠ d := by have := last j; omega
      have e : F i j - F j i = dot (Vᵀ i) (Eᵀ j) - dot (Eᵀ i) (Vᵀ j) :=
        congrArg (fun A : Mat H => A i j) (skew_identity hm ht V (upper V) (upper_gram hv))
      have z : F j i = 0 := comm_below band V hij
      rw [z,sub_zero] at e
      rw [e]
      have h1 := abs_dot_le (Vᵀ i) (Eᵀ j)
      have h2 := abs_dot_le (Eᵀ i) (Vᵀ j)
      rw [hv,one_mul] at h1
      rw [hv,mul_one] at h2
      exact (abs_sub _ _).trans ((add_le_add (h1.trans (err j hj)) (h2.trans (err i hi))).trans
        (by linarith))
    · subst j
      exact (comm_diag ht band V ha adj i).trans (by linarith)
    · have z : F i j = 0 := comm_below band V hij
      rw [z,abs_zero]; positivity
  constructor
  · have h : ∑ i, normSq (dropCol E d i) = ∑ j, normSq ((dropCol E d)ᵀ j) := by
      unfold normSq
      rw [Finset.sum_comm]
      rfl
    change ∑ i, normSq (dropCol E d i) ≤ _
    rw [h]
    calc
      _ ≤ ∑ _ : Fin H, a^2 := by
        apply Finset.sum_le_sum
        intro j _
        by_cases hj : j = d
        · simp [normSq,dropCol,hj,sq_nonneg]
        have hcol : (dropCol E d)ᵀ j = Eᵀ j := by ext i; simp [dropCol,hj]
        rw [hcol,← norm_sq]
        exact pow_le_pow_left₀ (Proof.norm_nonneg _) (err j hj) 2
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        have hH : (H:ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast (show H ≤ H^2 by nlinarith)
        nlinarith only [mul_le_mul_of_nonneg_right hH (sq_nonneg a),sq_nonneg (a*H)]
  · calc
      _ ≤ ∑ _ : Fin H, ∑ _ : Fin H, (2*a)^2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact sq_le_sq.mpr ((b i j).trans (le_abs_self _))
      _ = _ := by simp; ring

/-- All the matrix hypotheses below are in physical coordinates. The last
column has no local-error hypothesis. -/
structure LocalData (M : Mat n) (r : ℕ → Vec n) (τ : ℝ) where
  T : Mat (height n)
  V : Rect n (height n)
  sym : isSymm T
  band : ∀ i j : Fin (height n), j.val+1 < i.val → T i j = 0
  box : ∀ w, 0 ≤ dot w (matVec T w) ∧ dot w (matVec T w) ≤ 225*normSq w
  ker : T *ᵥ reciprocal n r = 0
  unitCols : ∀ i, norm (Vᵀ i) = 1
  adjacent : ∀ i j : Fin (height n), i.val+1 = j.val →
    |T i j * (Vᵀ*V) i j| ≤ 10^17*(height n:ℝ)^2*τ
  column : ∀ j : Fin (height n), j.val < 30*n →
    norm ((M*V-V*T)ᵀ j) ≤ 10^17*(height n:ℝ)^2*τ

def LocalData.witness {M : Mat n} {r : ℕ → Vec n} {τ : ℝ}
    (A : LocalData M r τ) (hs : hasSpectralBounds M (1/4) 105)
    (ht : 0 ≤ τ) (hr : r 0 ≠ 0) : Witness n r τ := by
  let d : Fin (height n) := ⟨30*n,Nat.lt_succ_self _⟩
  let o : Fin (height n) := ⟨0,Nat.zero_lt_succ _⟩
  have last : ∀ i, i ≤ d := fun i => Nat.le_of_lt_succ i.isLt
  have h := projected_defects hs.2.2.1 A.sym A.band A.V A.unitCols d
    (by positivity) A.adjacent (fun j hj => A.column j (show j < d from lt_of_le_of_ne (last j) hj)) last
  rw [show 2*(10^17*(height n:ℝ)^2*τ)*height n = defectBudget n τ by unfold defectBudget; ring] at h
  exact physicalWitness hs A.T A.V (upper A.V) o d rfl rfl A.sym A.band A.box
    (upper_gram A.unitCols) (upper_zero _ rfl) h.1 h.2 A.ker hr

end IE43.Cutoff
