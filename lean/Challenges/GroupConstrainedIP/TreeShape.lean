module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.TreeMarkers

/-!
# Triangle order, inward stars and supported dependences
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Signed

open StarRefinement Polyhedra Assembly

variable {e v k : ℕ}

/-- Marker cardinality in Theorem 5.1. -/
def arity {e : ℕ} : Slot e → ℕ
  | .empty => 0
  | .single _ => 1
  | .triple _ => 3

/-- In Theorem 5.1 the head of each marker arc is the tail of the next, cyclically. -/
def Ordered (D : Graph v e) (f : Fin 3 → Fin e) :=
  DirectedTriangle D (Set.range f) ∧ ∀ i, D.head (f i) = D.tail (f (i+1))

/-- A star in Theorem 5.1 consists of all arcs incident to its center, directed inward from three
distinct neighbors. -/
def Inward (D : Graph v e) (S : Set (Fin e)) :=
  S.ncard = 3 ∧ ∃ c, S = {i | D.tail i = c ∨ D.head i = c} ∧
    (∀ i ∈ S, D.head i = c ∧ D.tail i ≠ c) ∧ Set.InjOn D.tail S

/-- The node types in Theorem 5.1 have ordered triangles, inward stars, or rank at most five with
no triples, respectively. Only tension graphs must be connected and nonempty. -/
def StrictShape (s : Fin k → Slot e) : Display e → Prop
  | .graphic _ D => D.Loopless ∧ ∀ j f, s j = .triple f → Ordered D f
  | .cographic _ D => D.Connected ∧ D.Loopless ∧
      ∀ j f, s j = .triple f → Inward D (Set.range f)
  | .matrix _ A => TotallyUnimodular A ∧ (overQ A).rank ≤ 5 ∧ ∀ j, (s j).short

/-- Theorem 5.1 requires the kernel vectors supported on the triple to be exactly the constant
triples there. -/
def LineOn {R : Type} [Zero R] (S : Set (Fin e)) (H : (Fin e → R) → Prop) :=
  ∀ y, (∀ i ∉ S, y i = 0) → (H y ↔ ∀ i ∈ S, ∀ j ∈ S, y i = y j)

end Signed

end GroupOptimization
