import Challenges.GroupConstrainedIP.Minimizer

/-! # Proposition 6.10, simultaneous minimization on a TU kernel

The single output vector contains a minimizer (or infeasibility) for each
group element in the numbering used to read the group table. The source
uses the equation format of Paper II with demand and target initialized
to zero. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Matrix

structure TUInput (G : Type) [Fintype G] where
  k : ℕ
  n : ℕ
  e : Fin (Fintype.card G) ≃ G
  T : Mat ℤ k n
  lower : Vec ℤ n
  upper : Vec ℤ n
  c : Vec ℤ n
  γ : Vec G n
  tu : TotallyUnimodular T

namespace TUInput

variable {G : Type} [AddCommGroup G] [Fintype G] (I : TUInput G)

def data (r : G) : Center.Data where
  p := I.k
  n := I.n
  L := ⟨_,G,inferInstance,I.e,I.γ,r⟩
  sys := ⟨I.T,0,some ∘ I.lower,some ∘ I.upper⟩
  c := ⟨I.c,fun _ ↦ 1,fun _ ↦ Nat.zero_lt_one⟩

def Feasible (r : G) (x : Vec ℤ I.n) : Prop :=
  I.T *ᵥ x = 0 ∧ I.lower ≤ x ∧ x ≤ I.upper ∧ evaluate I.γ x = r

def Reply (j : Fin (Fintype.card G)) (out : Value) : Prop :=
  (out = .ipAnswer (.infeasible (n := I.n)) ∧ ∀ x, ¬ I.Feasible (I.e j) x) ∨
  ∃ x, out = .ipAnswer (.optimal x) ∧ I.Feasible (I.e j) x ∧
    ∀ y, I.Feasible (I.e j) y → evaluate I.c x ≤ evaluate I.c y

def AllReplies (out : Value) : Prop :=
  ∃ y, out = .vec (Fintype.card G) y ∧ ∀ j, I.Reply j (y j)

end TUInput

/-- Proposition 6.10. The dimension charge does not depend on coefficient widths. -/
def SimultaneousTU : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ (p : ICode) (d e : ℕ),
    ∀ I : TUInput G, Runs p d e (I.k + I.n + Fintype.card G) (I.data 0).input I.AllReplies

end GroupOptimization.GeneralDeltaIP.Paper.S6
