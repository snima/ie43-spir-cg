/- Authors: Nima Sahraneshinsamani -/
import Proof.Normalized

noncomputable section
namespace IE43.Cutoff
open Proof
set_option maxHeartbeats 1500000
variable {n : ℕ} {M : Mat n} {c : Vec n} {ε γ u : ℝ}

/-- The error maps may depend on the step. The three vector updates use
different rounding errors. rho denotes the relative error of the stored dot. -/
structure Arithmetic (n : ℕ) (γ u : ℝ) where
  rho : ℕ → Vec n → ℝ
  sigma : ℕ → Vec n → Vec n → ℝ
  divA : ℕ → ℝ → ℝ → ℝ
  divB : ℕ → ℝ → ℝ → ℝ
  axpy : Fin 3 → ℕ → Vec n → ℝ → Vec n → Vec n
  br : ∀ i r, |rho i r| ≤ γ
  bs : ∀ i p q, |sigma i p q| ≤ γ*norm p*norm q
  ba : ∀ i x y, |divA i x y| ≤ u
  bb : ∀ i x y, |divB i x y| ≤ u
  bv : ∀ k i x a p, norm (axpy k i x a p) ≤ 3*u*(norm x+|a| * norm p)

structure State (n : ℕ) where
  x : Vec n
  r : Vec n
  p : Vec n

namespace Arithmetic
variable (F : Arithmetic n γ u) (op : ℕ → Vec n → Vec n)
def rr (i : ℕ) (r : Vec n) := normSq r*(1+F.rho i r)
def den (i : ℕ) (p : Vec n) := dot p (op i p)+F.sigma i p (op i p)
def alpha (i : ℕ) (s : State n) :=
  F.rr i s.r / F.den op i s.p * (1+F.divA i (F.rr i s.r) (F.den op i s.p))
def nextR (i : ℕ) (s : State n) :=
  add (sub s.r (smul (F.alpha op i s) (op i s.p)))
    (F.axpy 1 i s.r (-(F.alpha op i s)) (op i s.p))
def beta (i : ℕ) (s : State n) :=
  F.rr (i+1) (F.nextR op i s) / F.rr i s.r *
    (1+F.divB i (F.rr (i+1) (F.nextR op i s)) (F.rr i s.r))
def advance (i : ℕ) (s : State n) : State n :=
  ⟨add (add s.x (smul (F.alpha op i s) s.p)) (F.axpy 0 i s.x (F.alpha op i s) s.p),
   F.nextR op i s,
   add (add (F.nextR op i s) (smul (F.beta op i s) s.p))
     (F.axpy 2 i (F.nextR op i s) (F.beta op i s) s.p)⟩

/-- Totalized real recurrence. Only the states through the first stop are used. -/
def run (c : Vec n) : ℕ → State n
  | 0 => ⟨0,c,c⟩
  | i+1 => F.advance op i (run c i)

def toTrace (c : Vec n) (err : ∀ i p, norm (sub (op i p) (matVec M p)) ≤ ε*norm p) :
    FPCGTrace M c ε γ u := by
  let S := F.run op c
  exact {
    x := fun i => (S i).x
    r := fun i => (S i).r
    p := fun i => (S i).p
    q := fun i => op i (S i).p
    dx := fun i => F.axpy 0 i (S i).x (F.alpha op i (S i)) (S i).p
    dr := fun i => F.axpy 1 i (S i).r (-(F.alpha op i (S i))) (op i (S i).p)
    dp := fun i => F.axpy 2 i (F.nextR op i (S i)) (F.beta op i (S i)) (S i).p
    dq := fun i => sub (op i (S i).p) (matVec M (S i).p)
    alpha := fun i => F.alpha op i (S i)
    beta := fun i => F.beta op i (S i)
    theta_rho := fun i => F.rho i (S i).r
    theta_alpha := fun i => F.divA i (F.rr i (S i).r) (F.den op i (S i).p)
    theta_beta := fun i => F.divB i (F.rr (i+1) (F.nextR op i (S i))) (F.rr i (S i).r)
    Delta_sigma := fun i => F.sigma i (S i).p (op i (S i).p)
    init_x := rfl
    init_r := rfl
    init_p := rfl
    q_def := by intro i; ext j; simp [add,sub]
    dq_bound := fun i => err i _
    theta_rho_bound := fun i => F.br i _
    theta_alpha_bound := fun i => F.ba i _ _
    theta_beta_bound := fun i => F.bb i _ _
    Delta_sigma_bound := fun i => F.bs i _ _
    alpha_def := fun _ => rfl
    x_step := fun _ => rfl
    dx_bound := fun i => F.bv 0 i _ _ _
    r_step := fun _ => rfl
    dr_bound := fun i => by
      simpa only [abs_neg] using F.bv 1 i (S i).r (-(F.alpha op i (S i))) (op i (S i).p)
    beta_def := fun _ _ => rfl
    p_step := fun _ _ => rfl
    dp_bound := fun i _ => F.bv 2 i (F.nextR op i (S i)) (F.beta op i (S i)) (S i).p
  }

def reaches (c : Vec n) (k : ℕ) : Prop := k = stop n u ∨ (F.run op c k).r = 0

def index (c : Vec n) : ℕ := by
  classical
  exact Nat.find (show ∃ k, F.reaches op c k from ⟨stop n u, Or.inl rfl⟩)

def answer (c : Vec n) := (F.run op c (F.index op c)).x

lemma first_stop (c : Vec n) :
    F.index op c ≤ stop n u ∧ F.reaches op c (F.index op c) ∧
      ∀ j < F.index op c, (F.run op c j).r ≠ 0 := by
  classical
  let h : ∃ k, F.reaches op c k := ⟨stop n u,Or.inl rfl⟩
  exact ⟨Nat.find_min' h (Or.inl rfl),Nat.find_spec h,
    fun _ hj hz => Nat.find_min h hj (Or.inr hz)⟩

theorem solve (hn : 0 < n) (spec : hasSpectralBounds M (1/4) 105)
    (he : 0 ≤ ε) (hu : 0 < u) (hg : u ≤ γ) (hs : small n ε γ)
    (err : ∀ i p, norm (sub (op i p) (matVec M p)) ≤ ε*norm p)
    (c y : Vec n) (hy : matVec M y = c) :
    F.index op c ≤ logSteps u ∧ F.index op c ≤ 30*n ∧
    (∀ i < F.index op c, F.den op i (F.run op c i).p ≠ 0 ∧ F.rr i (F.run op c i).r ≠ 0) ∧
    norm (sub (F.answer op c) y) ≤ 10^23*(height n:ℝ)^5*(ε+γ)*norm c := by
  obtain ⟨hk,term,nz⟩ := F.first_stop op c
  have hd := hk.trans (min_le_left (30*n) (logSteps u))
  let tr := F.toTrace op c err
  refine ⟨hk.trans (min_le_right _ _),hd,?_,
    ordinary_cg hn spec tr he hu hg hs hk term nz y hy⟩
  intro i hi
  have h := active spec tr he hu hg hs hd nz i hi
  exact ⟨h.2.1,h.2.2.1⟩
end Arithmetic
end IE43.Cutoff
