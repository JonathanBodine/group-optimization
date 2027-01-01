import GeneralDeltaChallenges.AstraWalksConsume

/-! # Emptying a leaf, including all intermediate singleton emissions (N.8) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable (P : Family n k C)

def initial (C : ℕ) : Config n k where
  cur _ := 0
  budget _ := a C
  ban _ := ∅

def cross (S : Mask n) (i : Fin k) := (range (P.last i)).filter fun t ↦
  ¬ (P.x i t ∈ S ↔ P.x i (t+1) ∈ S)

/-- All nonheavy occurrences belong to one portion. The bound allows
every heavy occurrence to be crossing simultaneously. -/
def Few (S : Mask n) := ∀ heavy < fragments C,
  heavy + ∑ i, (cross P S i).card ≤ 5*fragments C

variable (basic : Mask n → Prop) (later : Mask n)

structure Inputs : Prop where
  includes : ∀ Y, IsBall P Y → basic Y
  apart : Disjoint P.T later
  branch : ∃ B : Finset (Mask n), B.card ≤ 2*height C ∧ (∀ Y ∈ B, basic Y) ∧
    Depends B P.T ∧ Depends B later

def Segment (R S Y : Mask n) (u : Fin n) :=
  S ⊂ R ∧ Form basic (complexity C) R ∧ Form basic (complexity C) S ∧
  Form basic (complexity C) Y ∧
  let Q := (R \ S) ∩ Y
  (∀ x ∈ Q, P.d u x ≤ 1/4 ∧ P.d x u ≤ 1/4) ∧ Few P R ∧
    ∀ V, S ⊆ V → V ⊆ R \ Q → Few P V

/-- Fuel is an upper bound on the number of configuration updates. The
universal premise certifies every legal choice, including any tie-break. -/
inductive Sweep : Config n k → ℕ → Prop
  | done {A f} : remaining P A = ∅ → Sweep A f
  | step {A f} :
    (∃ s j, Choice P A s j) →
    (∀ s j, Choice P A s j →
      Segment P basic (remaining P A ∪ later) (remaining P (update P A s j) ∪ later)
        (stencil P A s j) (head P A j)) →
    (∀ s j, Choice P A s j → Sweep (update P A s j) f) →
    Sweep A (f+1)

def EmptyLeaf : Prop :=
  ∀ {n k C : ℕ} (P : Family n k C) (basic : Mask n → Prop) (later : Mask n),
    Inputs P basic later →
    let A : Config n k := initial (C := C)
    let R := P.T ∪ later
    let S := remaining P A ∪ later
    Form basic (complexity C) R ∧ Form basic (complexity C) later ∧
    (S = R ∨ ∃ u, Segment P basic R S ∅ u) ∧ Sweep P basic later A (4*fragments C*n)

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
