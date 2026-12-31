import GeneralDeltaChallenges.MarkInside

/-! # Distinct vertices witnessing the votes, and a large connected set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

def Anchors (G : Ends ι V) (e : C → Fin 3 → ι) (p : C → V) :=
  Injective p ∧ ∀ c, votes (e c) {i | Incident G i (p c)}

def Assign : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
    Network G cog e a → ∃ p, Anchors G e p

def Big [Fintype C] (e : C → Fin 3 → ι) (p : C → V) (D : Set ι) (K : Set V) :=
  Fintype.card C < 2 * ((side e univ Dᶜ).filter (fun c ↦ p c ∈ K)).card

/-- Delete a minority set of whole marks and a bounded set of
vertices containing its entire vertex boundary. -/
def LargeSet : Prop :=
  ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (p : C → V) (D : Set ι) (Z : Set V), Network G cog e a → Anchors G e p →
    Clean e univ D → border G D ⊆ Z →
    8 * (Z.ncard + (side e univ D).card + 1) ≤ Fintype.card C →
      ∃ K, Disjoint K Z ∧ Joined G Dᶜ K ∧ Big e p D K

end GroupOptimization.GeneralDeltaIP.Mark
