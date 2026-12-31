import GeneralDeltaChallenges.MarkLink

/-! # Compressing a shore of a smallest marked minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C : Type}

def Bare (e : C → Fin 3 → ι) (X : Set ι) : Prop :=
  ∀ c j, e c j ∉ X

/-- A clean cut already keeps a subset of one mark on one side.
A bare set with every nonzero pair sum represented can be moved to
one side without changing any marked vote. -/
def Movable (B : Submodule (ZMod 2) (ι → ZMod 2)) (e : C → Fin 3 → ι)
    (X Q H : Set ι) : Prop :=
  (∃ c, Q ⊆ Set.range (e c)) ∨ (Bare e Q ∧ Sums (center B H) Q (Q ∪ Xᶜ))

def Stop : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι) (X Q H : Set ι), Smallest B e → Q ⊆ X → H ⊆ X \ Q →
    Bare e (X \ Q) → Movable B e X Q H → Holds B X Q H (cutOrder B X) → X ⊆ Q

def TripleTest : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Frame B e →
    (∀ c, Triangle B (e c)) ∧
    ∀ c d, c ≠ d → ∀ i j, ∃ x ∈ B, x (e c i) ≠ x (e d j)

def SimpleFrame : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Smallest B e → Simple B

end GroupOptimization.GeneralDeltaIP.Mark
