import GeneralDeltaChallenges.Mirror

/-! # Negative packing under contraction of connected classes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Classical

namespace Mirror

variable {V U : Type} (G : Mirror V) (J : Mirror U) (π : V → U)

def Contraction [Fintype V] : Prop :=
  Function.Surjective π ∧ (∀ x, π (G.rev x) = J.rev (π x)) ∧
  (∀ u v, J.adj u v → ∃ x y, π x = u ∧ π y = v ∧ G.adj x y) ∧
    (∀ x y, π x = π y → J.rev (π x) ≠ π x →
      ∃ n, G.Walk (univ.filter fun z ↦ π z = π x) n x y)

def survives [Fintype V] (J : Mirror U) (π : V → U) : Finset V :=
  univ.filter fun x ↦ J.rev (π x) ≠ π x

end Mirror

def PackingContraction : Prop :=
  ∀ {V U : Type} [Fintype V] [Fintype U] (G : Mirror V) (J : Mirror U)
    (π : V → U), G.Contraction J π → ∀ q, G.Pack (J.survives π) q → J.Pack univ q

end GroupOptimization.GeneralDeltaIP.Gain
