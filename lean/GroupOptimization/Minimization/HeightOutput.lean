import GroupOptimization.Minimization.LayerPrograms

/-!
# Computing the integer witness, objective and unbounded direction

An integer vector is returned in exact rational registers, each carrying
an integer value. The three statuses have different tags.
-/

namespace GroupOptimization.GroupSFM.Machine

open Height

namespace Value

variable {n : ℕ}

def heights (z : Fin n → ℤ) := rats fun v ↦ (z v : ℚ)

theorem heights_injective : Function.Injective (@heights n) := by
  intro z w he
  unfold heights rats at he
  injection he with _ h
  funext i
  exact Int.cast_injective (α := ℚ) (rat.inj (congrFun h i))

end Value

end GroupOptimization.GroupSFM.Machine
