-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.LRPlanarity.Defs
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Forest facts for the leaf attachment order

Part IV, Section 7b of the planarity note builds the neighborhood one leaf
at a time. Along a parent edge the search depth increases by one. Hence
ancestor paths increase depth, every vertex has a root ancestor, and a
maximum-depth descendant has no child. These facts justify the finite
rooted-tree order used by the geometric construction.
-/

public section
namespace GraphMinor.LRPlanarity

/-- Search depth cannot decrease along an ancestor path. -/
theorem ancestor_depth_le {N : ℕ} {G : SimpleGraph (Fin N)} {T : Forest N}
    (hT : T.IsDFS G) {u v : Fin N} (h : T.Ancestor u v) : T.depth u ≤ T.depth v := by
  induction h with
  | refl => exact le_rfl
  | @tail w v hpath hparent ih =>
    rw [(hT.2.1 w v hparent).2]
    exact ih.trans (Nat.le_succ _)

/-- Search depth strictly increases between distinct comparable vertices. -/
theorem strict_ancestor_depth_lt {N : ℕ} {G : SimpleGraph (Fin N)} {T : Forest N}
    (hT : T.IsDFS G) {u v : Fin N} (h : T.Ancestor u v) (hne : u ≠ v) :
    T.depth u < T.depth v := by
  cases h with
  | refl => exact (hne rfl).elim
  | @tail w v hpath hparent =>
    rw [(hT.2.1 w v hparent).2]
    exact (ancestor_depth_le hT hpath).trans_lt (Nat.lt_succ_self _)

/-- Every search vertex is below a root. Recursing to its parent strictly
reduces its depth. -/
theorem exists_root_ancestor {N : ℕ} {G : SimpleGraph (Fin N)} {T : Forest N}
    (hT : T.IsDFS G) (v : Fin N) :
    ∃ root, T.parent root = none ∧ T.Ancestor root v := by
  suffices ∀ n, ∀ v : Fin N, T.depth v = n →
      ∃ root, T.parent root = none ∧ T.Ancestor root v by
    exact this _ v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hv
    cases hparent : T.parent v with
    | none => exact ⟨v, hparent, Relation.ReflTransGen.refl⟩
    | some u =>
      have hdepth := (hT.2.1 u v hparent).2
      have hlt : T.depth u < n := by
        rw [← hv, hdepth]
        exact Nat.lt_succ_self _
      obtain ⟨root, hroot, hanc⟩ := ih _ hlt u rfl
      exact ⟨root, hroot, hanc.tail hparent⟩

end GraphMinor.LRPlanarity
