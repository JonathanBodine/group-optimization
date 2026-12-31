import GeneralDeltaChallenges.CliqueThrough
import GeneralDeltaChallenges.CliqueInner
import GeneralDeltaChallenges.CliqueChooseRegion

/-! # Eliminating all folded through gains in one more selection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def NoThroughGain (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) :=
  ∀ i, ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∀ x,
    Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) tag i) x → f x = pair u v → g x = 0

def StableThrough : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y R' Y' : Set M),
    (∀ i, (boundary A tag f i).ncard ≤ 3) → Cleared A tag f g R →
    R' ⊆ R → Y ⊆ Y' → (∀ i, ∀ u ∈ R', ∀ v ∈ R', u ≠ v → ∀ x,
      Pair.Elementary (privateSpace (fold A f (R ∪ Y)ᶜ) tag i) x → f x = pair u v →
        g x = 0) → NoThroughGain A tag f g R' Y'

def EliminateThrough : Prop :=
  ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ s : ℕ, 5 ≤ s → ∃ n : ℕ, 5 ≤ n ∧
    ∀ {E M : Type} [Fintype E] [Nonempty E] [Fintype M] [Nonempty M] {l : ℕ}
      (U A W : Space E) (Q P : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
      (q : Edge n → E) (p : M → M) (r : Fin n → M) (Y : Set M) (B : Set (M ⊕ E)),
    WithCap D U → SplitDisplay U Q l tag A W f g → Region A P tag f q p r Y B →
    Cleared A tag f g (publicPart B) →
    ∃ (Z : Set M) (B' : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (v : Fin s → M),
      Z ⊆ publicPart B ∧ Z.ncard ≤ z ∧ B' ⊆ B ∧
      Region A P tag f (q ∘ onEdges a) p v (Y ∪ Z) B' ∧
      NoThroughGain A tag f g (publicPart B') (Y ∪ Z)

def CleanRegion : Prop :=
  ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
    N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
    ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
      (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
      SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
      Cleared A tag f (g + d.comp f) (publicPart B) ∧
      NoThroughGain A tag f (g + d.comp f) (publicPart B) Y

end GroupOptimization.GeneralDeltaIP.Clique
