import GeneralDeltaChallenges.CliqueRegion

/-! # Restricting the public equations to an interior region -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}

def inners (T : C → Set M) (R : Set M) (i : C) : Set M :=
  if (T i ∩ R).Nontrivial then T i ∩ R else ∅

def fold (A : Space E) (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M) :=
  A ⊓ LinearMap.ker ((restrictCoords (ZMod 2) O).comp f)

def SeparateEnds (T : C → Set M) (R O : Set M) :=
  ∀ i j, (inners T R i).Nonempty → (inners T R j).Nonempty →
    ∀ v ∈ O, v ∈ T i → v ∈ T j → i = j

def OutsideUnique : Prop :=
  ∀ {M C : Type} (T : C → Set M) (Y : Set M) (B : Set (M ⊕ C)),
    B ⊆ retained Y → Closed (stars T) (retained Y) B →
    SeparateEnds T (publicPart B) (publicPart B ∪ Y)ᶜ

/-- The release needs to supply only the chosen links. It does not
assert anything about the remaining deleted contacts. -/
structure Slots (X : Space E) (S : Set E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (T : Set M) (r : M) (h : M → Bits (Fin k))
    (J : Set E) (slot : M → E) : Prop where
  inside : J ⊆ S
  used : J.Nonempty → T.Nonempty
  indep : ∀ x ∈ X, support x ⊆ J → x = 0
  link : ∀ v ∈ T, v ≠ r → slot v ∈ S ∧ slot v ∉ J ∧
    ∃ x ∈ X, support x ⊆ insert (slot v) J ∧ x (slot v) = 1 ∧
      f x = pair r v ∧ g x = h v

def FoldList : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    (U A : Space E) (tag : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R O : Set M) (r : E → M)
    (h : E → M → Bits (Fin k)),
    dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g → Independent A tag →
    SeparateEnds (boundary A tag f) R O →
    (∀ i, ∃ J slot, Slots (privateSpace (fold A f O) tag i) (tag ⁻¹' {i}) f g
      (inners (boundary A tag f) R i) (r i) (h i) J slot) →
    ∃ J, GraphList (center U J)
      (Wire.source (T := inners (boundary A tag f) R) (r := r))
      Wire.target (fun z ↦ h z.val.1 z.target)

end GroupOptimization.GeneralDeltaIP.Clique
