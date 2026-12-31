import GeneralDeltaChallenges.FlapsReplace

/-! # Singleton identity devices for every untouched coordinate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Device Scenery

variable {E V C M J I F : Type} {d m n l w t k : ℕ}

abbrev Out (S : Set E) (M : Type) := M ⊕ ↥Sᶜ

def Correspond (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V)
    (x : Bits E) (y : Bits (Out S M)) :=
  Compatible D s l r (x ∘ Subtype.val) (y ∘ Sum.inl) ∧
    ∀ e : ↥Sᶜ, x e.val = y (.inr e)

def Extend : Prop :=
  ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
    (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V),
    Joined D → Complete D.nodes s l r →
    ∃ (B : Pieces E (C ⊕ ↥Sᶜ) V) (t : Out S M → C ⊕ ↥Sᶜ) (a b : Out S M → V),
    Joined B ∧ Complete B.nodes t a b ∧
    ∀ x y, Correspond S D s l r x y ↔ Compatible B t a b x y

def Partial : Prop :=
  ∀ {E C V M : Type} [Fintype E] [Fintype C] [Fintype V] [Nontrivial V]
    (S : Set E) (D : Pieces S C V) (s : M → C) (l r : M → V),
    Joined D → Complete D.nodes s l r →
    ∀ (U : Space E) (W : Space (Out S M)),
    (∀ x, x ∈ U ↔ ∃ y ∈ W, Correspond S D s l r x y) →
    (∀ y ∈ W, ∃ x, Correspond S D s l r x y) → Compression U W

def Identity : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), Compression U U

end GroupOptimization.GeneralDeltaIP.Flaps
