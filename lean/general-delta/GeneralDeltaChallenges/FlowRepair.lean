import GeneralDeltaChallenges.FlowRoots

/-! # The cheap repair alternative for positive-gap instances -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs
open scoped Classical

def CheapRepair : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G], ∃ c K : ℕ, 0 < K ∧
    ∀ {J : Instance G} {E : Type} [Fintype E] (R : J.Roots E) (y : J.Word) (t : ℚ),
    J.Ready r → J.optimal y → 0 < t →
    (Fintype.card G + 1 : ℚ) * t < (J.excess y : ℚ) →
    ∃ H : AddSubgroup G, H ≠ ⊤ ∧ (J.rare H t).card ≤ (Fintype.card G)^2 ∧
      ¬ (∃ S : Finset (E × Bool), K * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ t ∧
         ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
           ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧
             ∀ j ∈ C.arcs, j ∈ S)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
