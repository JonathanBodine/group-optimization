import GeneralDeltaChallenges.RouteEnclose

/-! # Moving a minimum separator off low-degree centers -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Routing

open Finset Function Signed
open scoped Classical

variable {V I : Type} {G H : Net V} {Z X Y D A B S T R : Set V}
    {C : I → Set V} {x y u v : V} {t n : ℕ}

def near (G : Net V) (x : V) := {y | ∃ b, G.adj x y b}

def Ordinary (G : Net V) (R : Set V) :=
  ∀ v ∉ R, (near G v).ncard ≤ 3 ∧ near G v ⊆ R

def MoveBoundary : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (G : Net V) (C : I → Set V)
    (Z R A B : Set V), Full G C → Ordinary G R → Z ⊆ R → Least G C Z A B →
    (A ∩ B).ncard + 1 < Fintype.card I →
    ∃ X Y, Least G C Z X Y ∧ X ∩ Y ⊆ R

end GroupOptimization.GeneralDeltaIP.Routing
