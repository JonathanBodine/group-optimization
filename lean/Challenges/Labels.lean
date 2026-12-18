module

public import Challenges.Model

/-!
# Group labels in the two optimization problems
-/

@[expose] public section

namespace GroupOptimization.GroupSFM.Machine.Value

/-- Appendices D and J. Store each vertex or coordinate label as its index in the
fixed numbering of the group, in the order of the vertices or coordinates. -/
def labels {G : Type*} {m n : ℕ} (e : Fin m ≃ G) (γ : Fin n → G) : Value :=
  .vec n fun i ↦ groupIndex e (γ i)

end GroupOptimization.GroupSFM.Machine.Value
