import GeneralDeltaChallenges.CliqueFold

/-! # Realizing an optional through gain on the two visible contacts -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def ThroughBit (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R O : Set M)
    (β : Fin k) (i : E) (_ : M) (a : ZMod 2) :=
  a = 0 ∨ ∃ u ∈ R, ∃ v ∈ R, u ≠ v ∧ ∃ x,
    Pair.Elementary (privateSpace (fold A f O) tag i) x ∧ f x = pair u v ∧ g x β = 1

def ThroughSlots : Prop :=
  ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R O : Set M) (β : Fin k) (r : E → M) (w : E → Bits M),
    let T := inners (boundary A tag f) R
    SplitDisplay U Q l tag A W f g → Cleared A tag f g R → Disjoint R O →
    RootChoice T r → Allowed T (ThroughBit A tag f g R O β) w →
    ∀ i, ∃ (h : M → Bits (Fin k)), ∃ J slot,
      Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g (T i) (r i) h J slot ∧
      ∀ v ∈ T i, v ≠ r i → h v β = w i (r i) + w i v

def ThroughExclusion : Prop :=
  ∀ D k : ℕ, 2 ≤ D → ∃ s : ℕ, 1 ≤ s ∧
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
      (U A W : Space E) (Q : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (R O : Set M) (β : Fin k),
    WithCap D U → SplitDisplay U Q l tag A W f g → Cleared A tag f g R →
    Disjoint R O → SeparateEnds (boundary A tag f) R O →
    ¬ Extra (arms (inners (boundary A tag f) R) (ThroughBit A tag f g R O β)) s

end GroupOptimization.GeneralDeltaIP.Clique
