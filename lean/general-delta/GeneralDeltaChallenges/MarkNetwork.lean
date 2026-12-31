import GeneralDeltaChallenges.MarkEnds
import GeneralDeltaChallenges.MarkMinimal

/-! # Vertex boundaries of cuts in a graphic or cographic frame -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type}

/-- True selects the perpendicular space, whose marked triples are stars. -/
def model [Fintype ι] (G : Ends ι V) (cog : Bool) :=
  if cog then dual (tension G) else tension G

def Form (G : Ends ι V) (cog : Bool) (e : Fin 3 → ι) (a : Fin 3 → V) : Prop :=
  if cog then ∃ u, IsStar G e u a else IsCycle G e a

def touches (G : Ends ι V) (S : Set ι) : Set V :=
  {v | ∃ i ∈ S, Incident G i v}

def border (G : Ends ι V) (S : Set ι) : Set V :=
  touches G S ∩ touches G Sᶜ

def width (G : Ends ι V) (S : Set ι) := (border G S).ncard

def BoundaryRank : Prop :=
  ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (S : Set ι),
    cutOrder (tension G) S ≤ width G S - 1

def BoundaryLaws : Prop :=
  ∀ {ι V : Type} [Fintype V] (G : Ends ι V) (S T : Set ι),
    width G (S ∪ T) + width G (S ∩ T) ≤ width G S + width G T

structure Network [Fintype ι] [Fintype C] (G : Ends ι V) (cog : Bool)
    (e : C → Fin 3 → ι) (a : C → Fin 3 → V) : Prop extends Frame (model G cog) e where
  form : ∀ c, Form G cog (e c) (a c)
  lower : ∀ S, 2 * min (side e univ S).card (side e univ Sᶜ).card ≤ width G S - 1

def GraphStep : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ l : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
    l ≤ Fintype.card C → Network G cog e a → Exhibits (model G cog) e univ n

def ViaGraphs : Prop := GraphStep → Exteriors

end GroupOptimization.GeneralDeltaIP.Mark
