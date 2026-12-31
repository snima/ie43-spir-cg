/- Authors: Nima Sahraneshinsamani -/
import Proof.BudgetStep

noncomputable section
namespace IE43.LinearBudget
open Proof Cutoff
set_option maxHeartbeats 3000000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

lemma cancellation {v z w h q R d v' z' e : Vec n} {a t g A : ℝ} (ha : 0 < a)
    (hv : norm v = 1) (hr : norm R = t)
    (hq : q = add w h) (hre : R = add (sub v (smul a q)) d)
    (ht : R = smul t v') (hz : z' = add (add v' (smul (t*g) z)) e)
    (he : A = a*dot z q-1) :
    t*dot z' w = drift v z w +
      ((g*(1+A)-1)*t^2-A+dot d v+dot R d)/a +
      dot (sub z v) h-dot R h-g*t^2*dot z h+t*dot e w := by
  have h1 : dot R v = -A+a*drift v z w+a*dot (sub z v) h+dot d v := by
    rw [hre,dot_add_left,dot_sub_left,dot_self,← norm_sq,hv,dot_smul_left,
      he,hq,dot_add_left,dot_add_right,drift,dot_sub_left,dot_sub_left,dot_comm w v,dot_comm h v]
    ring
  have h2 : a*dot R q = dot R v-t^2+dot R d := by
    have hh : dot R R = dot R v-a*dot R q+dot R d := by
      conv_lhs => rhs; rw [hre]
      rw [dot_add_right,dot_sub_right,dot_smul_right]
    rw [dot_self,← norm_sq,hr] at hh
    linarith
  rw [h1,hq,dot_add_right] at h2
  rw [hq,dot_add_right] at he
  have h3 : t*dot z' w = dot R w + g*t^2*dot z w+t*dot e w := by
    rw [hz,dot_add_left,dot_add_left,dot_smul_left,ht,dot_smul_left]; ring
  rw [h3]
  field_simp
  linarith only [h2,congrArg (fun x : ℝ => g*t^2*x) he]

namespace Step
variable {tr : FPCGTrace M c ε γ u} {i : ℕ} (S : Step tr i)
include S
lemma cross (hn : 0 < sn tr (i+1)) :
    |ratio tr i*dot (pv tr (i+1)) (mv tr i)-cj tr i| ≤ 4000*noise ε γ := by
  let t := ratio tr i
  let g := 1+deltaBeta tr i
  let A := tr.alpha i*dot (pv tr i) (qq tr i)-1
  obtain ⟨hd,he⟩ := S.direction hn
  obtain ⟨ht,hu,hz⟩ := S.tratio
  have H := S.model
  have hγ := H.bounds.1
  have hε := H.he
  have hg : |g| ≤ 101/100 :=
    (ab (show |(1:ℝ)| ≤ 1 by norm_num) (betaRound tr i H)).trans (by linarith [H.bounds.2.1])
  have hgA : |g*(1+A)-1| ≤ 610*γ := by
    rw [show g*(1+A)-1 = deltaBeta tr i+g*A by unfold g; ring]
    exact (ab (betaRound tr i H) (mb hg S.alpha)).trans (by linarith)
  have hr : norm (rr tr i) ≤ 28 := by rw [tnorm tr i S.pos]; exact hu
  have ht' : |t| ≤ 28 := by rw [abs_of_nonneg ht]; exact hu
  have hdv := db S.dg S.data.unit.le
  have hrd := db hr S.dg
  have h₁ : |((g*(1+A)-1)*t^2-A+dot (drn tr i) (rv tr i)+dot (rr tr i) (drn tr i))/tr.alpha i|
      ≤ 73000000*γ := by
    rw [abs_div,abs_of_pos S.apos,div_le_iff₀ S.apos,sq]
    apply (ab (ab (sb (mb hgA (mb ht' ht')) S.alpha) hdv) hrd).trans
    linarith only [hγ,mul_le_mul_of_nonneg_left S.sizeA.lo hγ.le]
  have hhB := S.data.prod.trans (mul_le_mul_of_nonneg_left S.data.zu hε)
  have hv : norm (sub (pv tr i) (rv tr i)) ≤ 26 :=
    (Proof.norm_sub_le _ _).trans (by linarith only [S.data.zu,S.data.unit])
  have h₂ : |g*t^2*dot (pv tr i) (hh tr i)| ≤ 101/100*48^2*ε := by
    have p := db (le_refl (norm (pv tr i))) S.data.prod
    have b := mb (mb hg (show |t^2| ≤ t^2 by rw [abs_of_nonneg (sq_nonneg _)])) p
    have ht2 := pow_le_pow_left₀ (mul_nonneg ht (Proof.norm_nonneg _)) hz 2
    unfold t at b
    linarith only [b,mul_le_mul_of_nonneg_right ht2 hε]
  have h₃ := mb ht' (db he S.data.wu)
  have eq := cancellation (g := g) (A := A) S.apos S.data.unit
    (tnorm tr i S.pos) (qeq tr i) (req tr i) (rte tr i hn) hd rfl
  rw [eq,cj,show ∀ x y z b c d : ℝ, x+y+z-b-c+d-x = y+z-b-c+d by intros; ring]
  apply (ab (sb (sb (ab h₁ (db hv hhB)) (db hr hhB)) h₂) h₃).trans
  unfold noise
  linarith only [hγ,hε]

lemma nextDrift (hn : 0 < sn tr (i+1)) :
    |cj tr (i+1)| ≤ |cj tr i|+8000*noise ε γ := by
  obtain ⟨hd,he⟩ := S.direction hn
  have H := S.model
  have hγ := H.bounds.1
  have hg : |1+deltaBeta tr i| ≤ 101/100 :=
    (ab (show |(1:ℝ)| ≤ 1 by norm_num) (betaRound tr i H)).trans (by linarith [H.bounds.2.1])
  have hz : norm (pv tr (i+1)) ≤ 50 := by
    have e := mul_le_mul S.tratio.2.2 hg (abs_nonneg _) (by norm_num)
    rw [hd]
    apply (Proof.norm_add_le _ _).trans
    apply (add_le_add (Proof.norm_add_le _ _) he).trans
    rw [unit tr (i+1) hn,Proof.norm_smul,abs_mul,abs_of_nonneg S.tratio.1]
    linarith only [e,H.bounds.2.1]
  have hw : norm (mv tr (i+1)) ≤ 5250 := (norm_matVec_le H.spec _).trans (by linarith)
  have eq : cj tr (i+1) = cj tr i + ((1+deltaBeta tr i)*
      (ratio tr i*dot (pv tr (i+1)) (mv tr i)-cj tr i) +
      deltaBeta tr i*cj tr i + dot (ev tr i) (mv tr (i+1))) := by
    have sym : dot (pv tr i) (mv tr (i+1)) = dot (pv tr (i+1)) (mv tr i) := by
      rw [mv,dot_matVec_symm H.spec.2.2.1,dot_comm]; rfl
    rw [cj,drift,dot_sub_left]
    conv_lhs => lhs; lhs; rw [hd]
    rw [dot_add_left,dot_add_left,dot_smul_left,sym]
    ring
  rw [eq]
  apply (ab (le_refl _) (ab (ab (mb hg (S.cross hn)) (mb (betaRound tr i H) S.J)) (db he hw))).trans
  unfold noise
  linarith only [hγ,H.he]
end Step
end IE43.LinearBudget
