import GeneralDeltaChallenges.Numbering
import GeneralDeltaChallenges.FiberCode

/-! # An interface for branching on a graph of bounded odd-cycle packing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open GroupSFM.Machine GroupConstrainedIP

structure Cut (V : Type) where
  ready : Prop
  block : Finset V
  chosen : Finset V

variable {V : Type} {m : ℕ}

def Cut.encode (L : Numbering V) (a : Cut V) :=
  Value.pair (.bit (decide a.ready)) (.pair (L.bits a.block) (L.bits a.chosen))

def offers (L : Numbering V) (a : Fin m → Cut V) :=
  Value.vec m fun j ↦ (a j).encode L

def deficit (w : V → ℤ) (A S : Finset V) := (∑ x ∈ A, w x) - 2 * ∑ x ∈ S, w x

def near (G : Graph V) (A : Finset V) (w : V → ℤ) (S : Finset V) :=
  ∀ U ⊆ A, Independent G U → deficit w A S ≤ 3 * deficit w A U

/-- A list for the current region. In a later recursion the target set
may belong to a larger graph. Profit is zero outside the region. -/
structure Shortlist (G : Graph V) (A : Finset V) (w : V → ℤ) (a : Fin m → Cut V) : Prop where
  sound : ∀ j, (a j).ready → (a j).block ⊆ A ∧ Odd G (a j).block ∧ (a j).chosen ⊆ (a j).block
  upper : ∀ S, Independent G S → 0 ≤ deficit w A S
  empty : (¬ ∃ j, (a j).ready) → ∃ S ⊆ A, Independent G S ∧ deficit w A S = 0
  covers : (∃ j, (a j).ready) → ∀ S, Independent G S → near G A w S →
    ∃ j, (a j).ready ∧ (a j).chosen = S ∩ (a j).block

variable {n : ℕ}

def input (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ) : Value :=
  let L := Numbering.fin n
  .pair (.pair (.idx 1) (.rat 1)) (.pair (L.graph G) (.pair (L.bits A) (L.weights w)))

def ShortlistCode : Prop :=
  ∀ r : ℕ, ∃ (q : ICode) (d e : ℕ),
    ∀ {n : ℕ} (G : Graph (Fin n)) (A : Finset (Fin n)) (w : Fin n → ℤ),
      Pack G A r → Supported G A w →
        let x := input G A w
        Runs q d e (Gain.cost x) x fun out ↦
          ∃ m : ℕ, ∃ a : Fin m → Cut (Fin n), Shortlist G A w a ∧ out = offers (Numbering.fin n) a

end GroupOptimization.GeneralDeltaIP.Stable
