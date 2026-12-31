import GeneralDeltaChallenges.ShoreGroups

/-! # Refining a partition into private components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n : ℕ} {S : Family n} {p : Fin n → ℕ}

def block (Q P : Rational n) :=
  Q ≤ P ∧ Cap.rho Q = 1 ∧ Cap.rho P = 1 ∧ PortChart.tagged (modTwo Q) (modTwo P)

def Promising (L : Rational n) (S : Family n) :=
  ∀ i, block (segment L (S i) true) (segment L (S i) false)

def Refinement (L : Rational n) (S T : Family n) :=
  ∀ i (j : Domain S i),
    let Q := segment L (S i) true
    T (label S i j) = if ∀ b, same Q j b → j ≤ b
      then (groupOf Q j).image (label S i) else ∅

def RefineCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n r : Ω → ℕ} {S : ∀ i, Family (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ OddPivot.input (H i)) → SP E (fun i ↦ masks (S i)) →
    (∀ i, Partition (S i) ∧ Promising (Cap.rowSpace (H i)) (S i)) →
    ∃ T : ∀ i, Family (n i), SP E (fun i ↦ masks (T i)) ∧
      ∀ i, Refinement (Cap.rowSpace (H i)) (S i) (T i)

def Refines : Prop :=
  ∀ {n : ℕ} {S T : Family n} (L : Rational n), Partition S → Promising L S →
    Refinement L S T → Partition T ∧ Fitted L T ∧ ∀ W, graphic L W S → graphic L W T

end GroupOptimization.GeneralDeltaIP.Shore
