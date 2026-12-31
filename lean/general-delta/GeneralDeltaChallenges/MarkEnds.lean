import GeneralDeltaChallenges.MarkGraph

/-! # Endpoints of a marked triple in the graphic and cographic cases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

/-- An edge joins a and b in either orientation. -/
def Meets (G : Ends ι V) (i : ι) (a b : V) : Prop :=
  (G.tail i = a ∧ G.head i = b) ∨ (G.tail i = b ∧ G.head i = a)

def Incident (G : Ends ι V) (i : ι) (a : V) : Prop :=
  G.tail i = a ∨ G.head i = a

def IsStar (G : Ends ι V) (e : Fin 3 → ι) (u : V) (a : Fin 3 → V) : Prop :=
  Injective a ∧ (∀ i, a i ≠ u) ∧ (∀ i, Meets G (e i) u (a i)) ∧
    ∀ j, Incident G j u → j ∈ Set.range e

def IsCycle (G : Ends ι V) (e : Fin 3 → ι) (a : Fin 3 → V) : Prop :=
  Injective a ∧ Meets G (e 0) (a 0) (a 1) ∧ Meets G (e 1) (a 0) (a 2) ∧
    Meets G (e 2) (a 1) (a 2)

def Star : Prop :=
  ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (e : Fin 3 → ι),
    InternalFour (tension G) → 11 ≤ Fintype.card ι →
    Triangle (dual (tension G)) e → ∃ u a, IsStar G e u a

def Cycle : Prop :=
  ∀ {ι V : Type} [Fintype ι] [Fintype V] (G : Ends ι V) (e : Fin 3 → ι),
    Triangle (tension G) e → ∃ a, IsCycle G e a

end GroupOptimization.GeneralDeltaIP.Mark
