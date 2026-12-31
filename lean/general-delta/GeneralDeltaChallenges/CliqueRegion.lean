import GeneralDeltaChallenges.CliqueBranches

/-! # A balanced region in the public incidence graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M E : Type} {k l : ℕ} {U A W : Space E} {Q : Set E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {β : Fin k} {σ : E → Bits M} {F : E → Set M} {w : E → Bits M} {r : E → M}

variable {n z : ℕ} {Y : Set M} {B : Set (M ⊕ E)}
    {P : Set E} {q : Edge n → E} {p : M → M} {r : Fin n → M}

def publicPart (B : Set (M ⊕ E)) := Sum.inl ⁻¹' B

/-- Every elementary traversal between two retained contacts has zero gain.
For a fully retained, positive-rank cell this holds on its entire private space. -/
structure Cleared (A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R : Set M) : Prop where
  through : ∀ i, ∀ u ∈ R, ∀ v ∈ R, u ≠ v → ∀ x,
    Pair.Elementary (privateSpace A tag i) x → f x = pair u v → g x = 0
  whole : ∀ i, (boundary A tag f i).Nonempty → boundary A tag f i ⊆ R →
    ∀ x ∈ privateSpace A tag i, g x = 0

def ClearRegion : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (Y : Set M) (B : Set (M ⊕ E)) (σ : Fin k → E → Bits M) (F : Fin k → E → Set M),
    SplitDisplay U Q l tag A W f g → B ⊆ retained Y →
    Closed (stars (boundary A tag f)) (retained Y) B →
    (∀ β, ScalarSystem A tag f g β (σ β) (F β)) →
    (∀ β, ∃ p, Balanced (arms (boundary A tag f) (offer (σ β) (F β))) B p) →
    ∃ d : Reading M k, SplitDisplay U Q l tag A W f (g + d.comp f) ∧
      Cleared A tag f (g + d.comp f) (publicPart B)

structure Region [Fintype M] (A : Space E) (P : Set E) (tag : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (q : Edge n → E) (p : M → M) (r : Fin n → M)
    (Y : Set M) (B : Set (M ⊕ E)) : Prop where
  classes : ClassModel A P tag f q p r
  inside : B ⊆ retained Y
  closed : Closed (stars (boundary A tag f)) (retained Y) B
  away : ∀ i x, p x = p (r i) → x ∉ Y
  reps : ∀ i, r i ∈ publicPart B
  model : ∃ L : Fin n → Set (M ⊕ E), Full (stars (boundary A tag f)) L ∧
    (∀ i, L i ⊆ B) ∧ ∀ i x, Sum.inl x ∈ L i ↔ x ∈ publicPart B ∧ p x = p (r i)

def BalancedRegion : Prop :=
  ∀ D k : ℕ, 2 ≤ D → 1 ≤ k → ∃ z : ℕ, ∀ l s : ℕ, 5 ≤ s → ∃ N : ℕ,
    ∀ {E M : Type} [Fintype E] [Fintype M] {n : ℕ}
      (U A W : Space E) (q : Edge n → E) (P : Set E) (tag : E → E)
      (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k)),
    N ≤ n → WithCap D U → Specified U q P → SplitDisplay U (Set.range q) l tag A W f g →
    ∃ (Y : Set M) (B : Set (M ⊕ E)) (a : Fin s ↪o Fin n) (p : M → M) (r : Fin s → M)
      (d : Reading M k), Y.ncard ≤ z ∧ Region A P tag f (q ∘ onEdges a) p r Y B ∧
      SplitDisplay U (Set.range q) l tag A W f (g + d.comp f) ∧
      Cleared A tag f (g + d.comp f) (publicPart B)

end GroupOptimization.GeneralDeltaIP.Clique
