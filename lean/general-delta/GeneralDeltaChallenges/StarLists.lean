import GeneralDeltaChallenges.StarRepair

/-! # Any fixed number of disjoint deletion sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.StarRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E V F : Type} {L : Submodule ℚ (E → ℚ)} {W : Space E}
    {D k c h r : ℕ} {S : Set E} {Y : V → Set E} {T B : Finset V}

def removed (A : Fin h → Finset V) := univ.biUnion A

structure Trials [Fintype E] (L : Submodule ℚ (E → ℚ)) (W : Space E)
    (Y : V → Set E) (A : Fin h → Finset V) (r : ℕ) : Prop where
  apart : Pairwise fun i j ↦ Disjoint (A i) (A j)
  small : ∀ i, (A i).card ≤ r
  pass : ∀ i, ∀ v ∉ removed A,
    clean (project L (domain Y (A i))) (project W (domain Y (A i))) (localSet Y (A i) v)

def Repeat : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {D k : ℕ}
    (L : Submodule ℚ (E → ℚ)) (W : Space E), rho L ≤ D → distance (modTwo L) W ≤ k →
    ∀ (Y : V → Set E) (h : ℕ), ∃ A : Fin h → Finset V, Trials L W Y A (D * budget D k)

def star (a z : E → V) (v : V) := {e | a e ≠ z e ∧ (a e = v ∨ z e = v)}

def Marked (a z : E → V) (S : Finset V) (M : V → E → ℚ) :=
  ∀ v e, if v ∉ S ∧ e ∈ star a z v then M v e = 1 ∨ M v e = -1 else M v e = 0

def generated (M : V → E → ℚ) := Submodule.span ℚ (Set.range M)

def Stars : Prop :=
  ∀ {E V : Type} [Fintype E] (a z : E → V) (L : Submodule ℚ (E → ℚ)) (S : Finset V),
    (∀ v ∉ S, clean L (tension (ZMod 2) a z) (star a z v)) →
    ∃ M, Marked a z S M ∧ generated M ≤ L

def BinarySpan : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] (a z : E → V) (S : Finset V)
    (M : V → E → ℚ), Marked a z S M →
      distance (modTwo (generated M)) (tension (ZMod 2) a z) ≤
        S.card + (finrank ℚ (generated M) - finrank (ZMod 2) (tension (ZMod 2) a z)) ∧
      finrank (ZMod 2) (tension (ZMod 2) a z) ≤ finrank ℚ (generated M) + S.card

end GroupOptimization.GeneralDeltaIP.StarRepair
