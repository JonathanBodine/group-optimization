import GeneralDeltaChallenges.BorderChart

/-! # A shortest circuit in the two step graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Border

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Strip Replication

variable {I J K L R C S T E F : Type} {U W : Space I} {x y z : Bits I}
    {A B D H P Q X Y Z : Set I} {h k m n r s w : ℕ}

def successors (r : I → I → Prop) (D : Set I) :=
  D.Nonempty ∧ ∀ i ∈ D, ∃ j ∈ D, r i j

def bottom (r : I → I → Prop) (D : Set I) :=
  successors r D ∧ ∀ E ⊆ D, successors r E → E = D

def Short : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → I → Prop) (A : Set I), successors r A →
    ∃ D ⊆ A, bottom r D

def UniqueNext : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → I → Prop) (D : Set I), bottom r D →
    ∃ p : Equiv.Perm D, ∀ i j : D, r i.val j.val ↔ j = p i

def Period : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → I → Prop) (D : Set I) (p : Equiv.Perm D),
    bottom r D → (∀ i j : D, r i.val j.val ↔ j = p i) →
    ∃ k : ℕ, 0 < k ∧ k ≤ D.ncard ∧ ∀ i, p^[k] i = i

def Height : Prop :=
  ∀ {I : Type} [Fintype I] (r : I → I → Prop), (∀ D, ¬ successors r D) →
    ∃ f : I → ℕ, Injective f ∧ ∀ i j, r i j → f i < f j

end GroupOptimization.GeneralDeltaIP.Border
