module

public import GroupOptimization.Corollaries.ErdosPosa
import all GroupOptimization.EP.GainGraph

/-!
# Costs on closed walks

Subdivide a closed walk at a repeated tail. With nonnegative costs
a short closed walk has gain in the subgroup if every short simple
cycle does. Toll sums use heads, counting each occurrence.
-/

@[expose] public section

namespace GroupOptimization.Toll

open GainGraphs WallAccess PackingTransversals
open scoped Classical

variable {V E G : Type*} {D : GainMultidigraph V E G}

theorem sum_nonneg {X : Type*} {f : X → ℚ} (h : ∀ x, 0 ≤ f x) (l : List X) :
    0 ≤ (l.map f).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons]; exact add_nonneg (h _) ih

theorem entry_le {X : Type*} {f : X → ℚ} (h : ∀ x, 0 ≤ f x) {l : List X} {x : X}
    (hx : x ∈ l) : f x ≤ (l.map f).sum := by
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hx
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  linarith [sum_nonneg h a, sum_nonneg h b]

variable [AddCommGroup G]

end GroupOptimization.Toll
