import GeneralDeltaChallenges.DirectedPacking
import GeneralDeltaChallenges.PositivePacking

/-!
# Circulations as positive kernel words

The interface records only the binary feasible sets. It covers parallel
arcs, loops, any set of allowed labels, and an equation matrix with
redundant rows.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {V : Type} [DecidableEq V] {N h : ℕ}
  (tail head : Fin N → V) (F : Finset (Fin N)) (T : Matrix (Fin h) (Fin N) ℤ)

def Circulation (x : Fin N → ℤ) : Prop :=
  ∀ v, (∑ i, if tail i = v then x i else 0) = ∑ i, if head i = v then x i else 0

def consecutive : Digraph (Fin N) where
  Adj i j := i ∈ F ∧ head i = tail j

def FlowSystem : Prop :=
  ∀ x : Fin N → ℤ, (∀ i, x i = 0 ∨ x i = 1) →
    (T *ᵥ x = 0 ↔ Circulation tail head x)

def FlowPacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [DecidableEq V] {N h : ℕ}
    (tail head : Fin N → V) (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    FlowSystem tail head T → PackLimit T F k → Packed (PositiveWord T F) b

end GroupOptimization.GeneralDeltaIP.Packing
