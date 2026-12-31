import GeneralDeltaChallenges.MarkExits

/-! # Routing disjoint arms when a set of terminals has capacity one -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι V : Type}

def Near (G : Ends ι V) (E : Set ι) (x y : V) : Prop :=
  ∃ i ∈ E, Meets G i x y

/-- Propagation in the induced graph. This convention allows the
empty set and a single vertex. -/
def Joined (G : Ends ι V) (E : Set ι) (A : Set V) : Prop :=
  ∀ P : V → Prop, (∀ u ∈ A, ∀ v ∈ A, Near G E u v → P u → P v) →
    ∀ u ∈ A, P u → ∀ v ∈ A, P v

structure Arm (G : Ends ι V) (E : Set ι) (x y : V) (A : Set V) : Prop where
  start : x ∈ A
  finish : y ∈ A
  full : Joined G E A
  short : Joined G E (A \ {y})
  last : x ≠ y → ∃ v ∈ A \ {y}, Near G E v y

/-- X is a separator, A the reachable side, B forbidden vertices.
Dropping the single terminal representing H consumes one unit. -/
def Escape (G : Ends ι V) (E : Set ι) (B S T H : Set V) (k : ℕ) : Prop :=
  ∀ (X A : Set V) (drop : Bool), X.ncard + (if drop then 1 else 0) < k →
    S \ X ⊆ A → Disjoint A (B ∪ X) → Disjoint A T →
    (drop = false → Disjoint A H) →
    (∀ u ∈ A \ H, ∀ v, Near G E u v → v ∉ B ∪ X → v ∈ A) → False

def Arms : Prop :=
  ∀ {ι V I : Type} [Fintype V] [Fintype I] (G : Ends ι V) (E : Set ι)
    (B T H : Set V) (s : I → V), Injective s → Disjoint T H → Disjoint (Set.range s) B →
    Escape G E B (Set.range s) T H (Fintype.card I) →
      ∃ (y : I → V) (A : I → Set V),
        (∀ i, Arm G E (s i) (y i) (A i) ∧ Disjoint (A i) B ∧
          y i ∈ T ∪ H ∧ ∀ v ∈ A i, v ∈ T ∪ H → v = y i) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (∀ i j, y i ∈ H → y j ∈ H → i = j)

end GroupOptimization.GeneralDeltaIP.Mark
