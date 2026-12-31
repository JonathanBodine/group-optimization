import GeneralDeltaChallenges.CliqueNoThrough

/-! # A single old cell carries every visible pair of a folded component -/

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

def Pieces (X : Space E) (t : E → E) :=
  Independent X t ∧ ∀ e, Component X (t ⁻¹' {t e})

def Focused (T : E → Set M) (tag t : E → E) (R : Set M) :=
  ∀ e e', t e = t e' → ∀ u ∈ T (tag e) ∩ R, ∀ v ∈ T (tag e') ∩ R,
    u ≠ v → tag e = tag e'

def exterior (O : Set M) : Set (M ⊕ C) :=
  {z | Sum.elim (fun x ↦ x ∈ O) (fun _ ↦ True) z}

def Coupled (T : E → Set M) (O : Set M) (i j : E) :=
  Joined (stars T) (exterior O) (.inr i) (.inr j)

def FoldConnections : Prop :=
  ∀ {E M : Type} [Fintype E] (A : Space E) (tag t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (O : Set M),
    Independent A tag → Pieces (fold A f O) t →
    ∀ e e', t e = t e' → Coupled (boundary A tag f) O (tag e) (tag e')

def FoldFocus : Prop :=
  ∀ {E M : Type} [Fintype E] (A : Space E) (tag t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (Y : Set M) (B : Set (M ⊕ E)),
    Independent A tag → Pieces (fold A f (publicPart B ∪ Y)ᶜ) t →
    B ⊆ retained Y → Closed (stars (boundary A tag f)) (retained Y) B →
    Focused (boundary A tag f) tag t (publicPart B)

def sees (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M) (R : Set M)
    (i : E) := boundary X t f i ∩ R

def ParentCell (T : E → Set M) (tag t : E → E) (R : Set M) (i j : E) :=
  (∃ e, t e = i ∧ tag e = j) ∧
    ∀ e, t e = i → (T (tag e) ∩ R).Nonempty → tag e = j

def FindPrimary : Prop :=
  ∀ {E M : Type} [Fintype E] (A X : Space E) (tag t : E → E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (R : Set M),
    X ≤ A → Independent A tag → Focused (boundary A tag f) tag t R →
    ∀ i, (sees X t f R i).Nontrivial → ∃ j, ParentCell (boundary A tag f) tag t R i j ∧
      sees X t f R i ⊆ boundary A tag f j ∩ R ∧
      ∀ x ∈ privateSpace X t i, ∀ u ∈ R, f x u = f ((tag ⁻¹' {j}).indicator x) u

end GroupOptimization.GeneralDeltaIP.Clique
