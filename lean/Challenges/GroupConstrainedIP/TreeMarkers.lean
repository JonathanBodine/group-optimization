module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.NodeDisplays

/-!
# Rooted tree, marker sets and local kernels
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace Assembly

open StarRefinement Matrix

variable {e : ℕ}

/-- The tree in Theorem 5.1 has b nodes and k edges. Each edge alone crosses its child’s cut.
Propagation from the root expresses connectivity. -/
structure Rooted (b k : ℕ) where
  root : Fin b
  parent : Fin k → Fin b
  child : Fin k → Fin b
  branch : Fin k → Finset (Fin b)
  inside : ∀ e, child e ∈ branch e
  outside : ∀ e, parent e ∉ branch e
  start : ∀ e, root ∉ branch e
  cut : ∀ e j, e ≠ j → (parent j ∈ branch e ↔ child j ∈ branch e)
  connected : ∀ P : Fin b → Prop, P root → (∀ j, P (parent j) ↔ P (child j)) → ∀ v, P v

/-- An ordered copy of a marker set in Theorem 5.1. -/
inductive Slot (e : ℕ)
  | empty
  | single (i : Fin e)
  | triple (f : Fin 3 → Fin e)

namespace Slot

/-- Local elements used by a marker in Theorem 5.1. -/
def uses : Slot e → Set (Fin e)
  | .empty => ∅
  | .single i => {i}
  | .triple f => Set.range f

/-- The three elements of a marker triple in Theorem 5.1 are distinct. -/
def distinct : Slot e → Prop
  | .triple f => Function.Injective f
  | _ => True

/-- Theorem 5.1 allows only empty or singleton markers at matrix nodes. -/
def short : Slot e → Prop
  | .triple _ => False
  | _ => True

/-- Theorem 5.1 uses cyclic differences modulo three. Padding a singleton x by −x and zero
preserves equality of traces. Empty markers have zero trace. -/
def trace {R : Type} [AddCommGroup R] (s : Slot e) (x : Fin e → R) : Fin 3 → R :=
  match s with
  | .empty => 0
  | .single i => ![x i, -x i, 0]
  | .triple f => fun i ↦ x (f i) - x (f (i - 1))

end Slot

/-- The three local kernels of Theorem 5.1, with the same integer matrices interpreted
over R = ℤ and R = ℝ. Tension coordinates are differences of vertex potentials. -/
def Kernel {R : Type} [CommRing R] : Display e → (Fin e → R) → Prop
  | .graphic _ D, x => D.incidence.map (Int.castRingHom R) *ᵥ x = 0
  | .cographic v D, x => ∃ φ : Fin v → R, ∀ i, x i = φ (D.head i) - φ (D.tail i)
  | .matrix _ A, x => A.map (Int.castRingHom R) *ᵥ x = 0

end Assembly

end GroupOptimization
