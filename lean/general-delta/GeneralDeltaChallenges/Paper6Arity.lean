import GeneralDeltaChallenges.Paper2TUPivots
import GeneralDeltaChallenges.Block
import GeneralDeltaChallenges.TerminalStage
import GeneralDeltaChallenges.PortMarks

/-! # Theorem 6.3, anchored partitions for arity reduction

Every label in K is an edge of the artificial terminal clique. In the first
round a shore can include at most one of these edges. In the second round
the whole clique stays on the exterior shore. The tests use only the
binary row space, so signs need not be tracked during the searches.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity

open Matrix Binary Function Block
open S2.PivotSearch
open scoped Classical

abbrev F := ZMod 2
abbrev Rows (E : Type) := Submodule F (E → F)

variable {E : Type} {r n : ℕ}

def host (C : Chart F r n) (e : E ≃ Fin n) : Rows E :=
  Submodule.span F (Set.range (C.table.submatrix id e).row)

def Uniform (p : E → E) (D : Set E) :=
  ∀ ⦃i⦄, i ∈ D → ∀ ⦃j⦄, j ∈ D → p i = p j

def One (K D : Set E) := Set.Subsingleton (K ∩ D)

def Triple (q : E → E) (D : Set E) :=
  ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, q x ≠ q y ∧ q x ≠ q z ∧ q y ≠ q z

structure Lower (U : Rows E) (K : Set E) (q : E → E) : Prop where
  thin : ∀ j, cutOrder U (fiber q j) ≤ 1
  anchor : ∀ j, One K (fiber q j)
  done : ∀ D, Whole q D → cutOrder U D ≤ 1 → One K D → Uniform q D

structure Upper (U : Rows E) (K : Set E) (q p : E → E) : Prop where
  lower : Lower U K q
  coarse : ∀ ⦃x y⦄, q x = q y → p x = p y
  thin : ∀ j, cutOrder U (fiber p j) ≤ 2
  keep : ∀ j, Uniform q (fiber p j) ∨ Disjoint K (fiber p j) ∧ Triple q (fiber p j)
  done : ∀ D, Whole p D → cutOrder U D ≤ 2 → Disjoint K D →
    Triple q D → Uniform p D

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity
