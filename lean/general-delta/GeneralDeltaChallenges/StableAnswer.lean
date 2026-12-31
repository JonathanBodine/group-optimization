import GeneralDeltaChallenges.LabelledStable

/-! # Partial guarantees for labelled stable-set searches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM

namespace Labelled

variable {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
    (w : Fin n → ℤ)

/-- Any successful reply is feasible. The predicate specifies the
targets against which the reply must also be competitive. -/
def Answer (P : Finset (Fin n) → Prop) (b : Reply (Fin n)) :=
  valid G A L b ∧ ∀ Y, accepts G A L Y → P Y → succeeds w b Y

def sound (a : Cut (Fin n)) :=
  a.ready → a.block ⊆ A ∧ Odd G a.block ∧ a.chosen ⊆ a.block

def agrees (a : Cut (Fin n)) (Y : Finset (Fin n)) :=
  a.ready ∧ Y ∩ a.block = a.chosen

def matchesPrice (p : Proposal (Fin n)) (Y : Finset (Fin n)) :=
  p.set = Y ∨ goodPrice G A p.price Y

def Finish : Prop :=
  ∀ {n m g : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (L : Labelling.{0} n)
    (w : Fin n → ℤ) (a : Fin m → Proposal (Fin n)) (b : Reply (Fin n)),
    L.m ≤ g → Finds g G A w a →
    Answer G A L w (fun Y ↦ ∃ j, matchesPrice G A (a j) Y) b → optimal G A L w b

end Labelled

end GroupOptimization.GeneralDeltaIP.Stable
