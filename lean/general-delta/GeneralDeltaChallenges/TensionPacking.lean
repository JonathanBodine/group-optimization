import GeneralDeltaChallenges.HeightPacking

/-!
# Potential differences on a connected comparison graph

The preorder may identify vertices. For a directed graph, use its
reachability preorder. Connectivity here means that every proper
nonempty upper set is crossed. Only the allowed occurrences are shown.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {V : Type} [Preorder V] {N h : ℕ}
  (tail head : Fin N → V) (F : Finset (Fin N)) (T : Matrix (Fin h) (Fin N) ℤ)

/-- The order need not be antisymmetric, and multiple edges can
make the same comparison. -/
structure TensionSystem : Prop where
  rises : ∀ i ∈ F, tail i ≤ head i
  connected : ∀ U : Set V, UpCut U → ∃ i ∈ F, tail i ∉ U ∧ head i ∈ U
  kernel : ∀ x : Fin N → ℤ, On F x → (∀ i, x i = 0 ∨ x i = 1) →
    (T *ᵥ x = 0 ↔ ∃ g : V → ℤ, Monotone g ∧ ∀ i ∈ F, g (head i) - g (tail i) = x i)

def TensionPacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {V : Type} [Fintype V] [Preorder V] {N h : ℕ}
    (tail head : Fin N → V) (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    TensionSystem tail head F T → PackLimit T F k → Packed (PositiveWord T F) b

end GroupOptimization.GeneralDeltaIP.Packing
