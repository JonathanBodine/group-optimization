import GeneralDeltaChallenges.BorderCycle
import GeneralDeltaChallenges.BorderBand

/-! # Alternating arcs in repeated blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def narrow (B : Band R C S T) (p : I → R) (q : J → C) : Band I J S T :=
  ⟨pick B.middle p q,fun i j ↦ B.upper (p i) (q j),fun i j ↦ B.lower (p i) (q j)⟩

def step (B : Band R C S T) (x y : R) :=
  ∃ j, rise B x j = 1 ∧ fall B y j = 1

def circuit (B : Band R R S T) (p : Equiv.Perm R) :=
  (∀ i j, rise B i j = if i = j then 1 else 0) ∧
  (∀ i j, fall B i j = if i = p j then 1 else 0)

def NarrowValid : Prop :=
  ∀ {R C S T I J : Type} (B : Band R C S T) (p : I → R) (q : J → C) (s t : ℕ),
    valid (tile B t) → Injective p → Injective q → s ≤ t → valid (tile (narrow B p q) s)

def FindCircuit : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (D : Set R),
    successors (step B) D →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (p : I → R) (q : I → C)
      (f : Equiv.Perm I) (k : ℕ), Injective p ∧ Injective q ∧
        circuit (narrow B p q) f ∧ 0 < k ∧ k ≤ min (Fintype.card R) (Fintype.card C) ∧
        ∀ i, f^[k] i = i

def CircuitZero : Prop :=
  ∀ {R S T : Type} [Fintype R] [Nonempty R] (B : Band R R S T) (p : Equiv.Perm R)
    (k : ℕ), 0 < k → (∀ i, p^[k] i = i) → circuit B p → obstruction (tile B (k+k))

def Acyclic : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype C] (B : Band R C S T) (t : ℕ),
    2 * min (Fintype.card R) (Fintype.card C) ≤ t → valid (tile B t) →
    ∃ f : R ⊕ C → ℕ, Injective f ∧
      (∀ i j, rise B i j = 1 → f (.inl i) < f (.inr j)) ∧
      (∀ i j, fall B i j = 1 → f (.inr j) < f (.inl i))

end GroupOptimization.GeneralDeltaIP.Border
