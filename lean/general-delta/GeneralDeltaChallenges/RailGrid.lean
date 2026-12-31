import GeneralDeltaChallenges.RailGridLines

/-! # Transferring prescribed potentials to the grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid SquareTest Records Arcs

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

structure Drawing (f : Node p → Rim n) (g : F → Bool → Rim n)
    (w : Joint p → Set (Vertex n)) : Prop where
  nodes : Injective (rimCell ∘ f)
  links : ∀ i, cable (f (terminal i false)) (f (terminal i true)) (w i)
  openApart : ∀ i j, i ≠ j → Disjoint (w i) (w j)
  clear : ∀ i j, rimCell (f j) ∉ w i
  apart : ∀ i j, i ≠ j → Disjoint (slotSet g i) (slotSet g j)
  off : ∀ i j, rimCell (f j) ∉ slotSet g i
  avoid : ∀ i j, Disjoint (slotSet g i) (w j)
  sideEq : ∀ i, side (g i false) = side (g i true)

def Draw : Prop :=
  ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
    Lines f dir → Pins f g → ∃ w, Drawing f g w

def Fill : Prop :=
  ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {g : F → Bool → Rim n}
    {w : Joint p → Set (Vertex n)}, Drawing f g w →
    ∀ (y : Bits (Node p)) (z : Bits F) (u : Bits (Joint p)), ∃ x : Bits (Vertex n),
    (∀ i, x (rimCell (f i)) = y i) ∧ (∀ i, ∀ v ∈ slotSet g i, x v = z i) ∧
      ∀ i, ∀ v ∈ w i, x v = u i

def quiet (A : Set (Edge n)) (x : Bits (Vertex n)) :=
  ∀ e ∈ A, difference n x e = 0

def network (f : Node p → Rim n) (g : F → Bool → Rim n) :=
  ∃ (A : Set (Edge n)) (j : Joint p → Edge n),
    (∀ x, quiet A x →
      (∀ i, x (rimCell (g i false)) = x (rimCell (g i true))) ∧
      ∀ e, difference n x (j e) = x (rimCell (f (terminal e false))) +
        x (rimCell (f (terminal e true)))) ∧
    ∀ (y : Bits (Node p)) (z : Bits F), ∃ x, quiet A x ∧
      (∀ i, x (rimCell (f i)) = y i) ∧ ∀ i b, x (rimCell (g i b)) = z i

def Network : Prop :=
  ∀ {F : Type} {n p : ℕ} {f : Node p → Rim n} {dir : Bool} {g : F → Bool → Rim n},
    Lines f dir → Pins f g → network f g

end GroupOptimization.GeneralDeltaIP.RailGrid
