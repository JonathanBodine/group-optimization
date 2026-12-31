import GeneralDeltaChallenges.CliqueFocus

/-! # Public readings of the folded components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}

/-- The ordinary coordinates still use their original names. The
coordinates in Y and the gains will form the finite set of hub values. -/
structure Visible [Fintype M] (X : Space E) (t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M) : Prop where
  pieces : Pieces X t
  apart : Disjoint R Y
  live : ∀ x ∈ X, support (f x) ⊆ R ∪ Y
  even : ∀ x ∈ X, ∑ v, f x v = 0
  small : ∀ i, (sees X t f R i).ncard ≤ 3
  pair : ∀ i, ∀ x, Pair.Elementary (privateSpace X t i) x →
    ∀ u ∈ R, ∀ v ∈ R, u ≠ v → f x u ≠ 0 → f x v ≠ 0 →
      f x = Relations.pair u v ∧ g x = 0
  three : ∀ i, 3 ≤ (sees X t f R i).ncard → ∀ x ∈ privateSpace X t i,
    support (f x) ⊆ R ∧ g x = 0

def VisibleComponents : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R Y : Set M), SplitDisplay U Q l tag A W f g → Disjoint R Y →
    Cleared A tag f g R → NoThroughGain A tag f g R Y →
    Pieces (fold A f (R ∪ Y)ᶜ) t → Focused (boundary A tag f) tag t R →
    Visible (fold A f (R ∪ Y)ᶜ) t f g R Y

def Represents (T H : E → Set M) :=
  ∃ φ : E → E, Set.InjOn φ {i | (T i).Nonempty} ∧
    ∀ i, (T i).Nonempty → T i ⊆ H (φ i)

def OldCenters : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k l : ℕ}
    (U A W : Space E) (Q : Set E) (tag t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (g : Bits E →ₗ[ZMod 2] Bits (Fin k))
    (R O : Set M), SplitDisplay U Q l tag A W f g → Disjoint R O →
    Pieces (fold A f O) t → Focused (boundary A tag f) tag t R →
    Represents (inners (boundary A tag f) R) (sees (fold A f O) t f R)

def TransferBranches : Prop :=
  ∀ {E M : Type} {n : ℕ} (T H : E → Set M) (L : Fin n → Set (M ⊕ E)),
    Represents T H → Full (stars T) L → (∀ i, ∃ x, Sum.inl x ∈ L i) →
    ∃ P : Fin n → Set (M ⊕ E), Full (stars H) P ∧
      ∀ i x, Sum.inl x ∈ P i ↔ Sum.inl x ∈ L i

end GroupOptimization.GeneralDeltaIP.Clique
