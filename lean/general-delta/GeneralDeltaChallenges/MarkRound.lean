import GeneralDeltaChallenges.MarkNetwork

/-! # Rounding physical edge cuts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} [Fintype C]

/-- The chosen side includes all edges of each mark voting for it,
none from the others, and all its original unmarked edges. -/
def rounded (e : C → Fin 3 → ι) (M : Finset C) (S : Set ι) : Set ι :=
  {z | (∃ c ∈ M, z ∈ Set.range (e c) ∧ votes (e c) S) ∨
    ((∀ c ∈ M, z ∉ Set.range (e c)) ∧ z ∈ S)}

def RoundBoundary : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (S : Set ι), Network G cog e a →
      let T := rounded e univ S
      Clean e univ T ∧ side e univ T = side e univ S ∧ width G T ≤ width G S ∧
        ∀ R ⊆ S, Clean e univ R → R ⊆ T

end GroupOptimization.GeneralDeltaIP.Mark
