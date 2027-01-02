module

public import GroupOptimization.Statements.DirectedPaths
import all GroupOptimization.EP.BrambleDichotomy

/-! # Relative minimality inside a prescribed union of arcs

Apply the earlier minimal replacement lemma to the smaller ambient
graph, so each step outside the reference graph is an original step.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Flow

open DirectedPaths BrambleWall

variable {U : Type} [Fintype U] [DecidableEq U] {D H : Digraph U} {n : ℕ}

public theorem subReplacement (P : Linkage D n) (h : H ≤ D) :
    ∃ Q : Linkage D n, Q.starts = P.starts ∧ Q.ends = P.ends ∧
      Q.arcGraph ≤ H ⊔ P.arcGraph ∧ RelMinimal Q H := by
  obtain ⟨L,left,right,minimal⟩ :=
    minimalReplacement (inGraph P (show P.arcGraph ≤ H ⊔ P.arcGraph from le_sup_right))
      H le_sup_left
  exact ⟨liftFamily L (sup_le h (arcs_le P)),left,right,arcs_le L,minimal⟩

end GroupOptimization.DeltaModularIP.Shared.Flow
