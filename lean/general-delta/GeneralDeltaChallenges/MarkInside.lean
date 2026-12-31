import GeneralDeltaChallenges.MarkArms
import GeneralDeltaChallenges.MarkRound

/-! # Paths from the three corners through a sampled piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def interior (L : Set ι) (r : Fin 3 → ι) := L \ Set.range r

/-- Three disjoint connected sets inside a piece, ending at all
the exits and, if there are two exits, one old boundary vertex. -/
structure Pieces (G : Ends ι V) (Y L : Set ι) (r : Fin 3 → ι) (a y : Fin 3 → V)
    (A : Fin 3 → Set V) : Prop where
  each : ∀ j, Arm G (interior L r) (a j) (y j) (A j)
  inside : ∀ j, A j ⊆ touches G L
  disjoint : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  ends : ∀ j, y j ∈ exits G Y L ∪ border G Y
  all : exits G Y L ⊆ Set.range y
  stop : ∀ j, ∀ v ∈ A j, v ∈ exits G Y L ∪ border G Y → v = y j

def InnerTest : Prop :=
  ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
    2 * (allowance s + s) ≤ Fintype.card C →
    Network G cog e a → Pool G e s 2 Y F L → Exits G s 2 Y T L → T ⊆ F → c ∈ T →
    Escape G (interior (L c) (e c)) ∅ (Set.range (a c))
      (exits G Y (L c)) (border G Y) 3

def InnerArms : Prop :=
  ∀ {ι V C : Type} [Fintype ι] [Fintype V] [Fintype C]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d : ℕ) (Y : Set ι) (F T : Finset C) (L : C → Set ι) (c : C), 3 ≤ s →
    2 * (allowance s + s) ≤ Fintype.card C →
    Network G cog e a → Pool G e s d Y F L → Exits G s d Y T L → T ⊆ F → c ∈ T →
    ∃ y A, Pieces G Y (L c) (e c) (a c) y A

end GroupOptimization.GeneralDeltaIP.Mark
