import GeneralDeltaChallenges.StripEdges
import GeneralDeltaIP.LinearWidth.Results
import GeneralDeltaIP.TraversalWidth.Results

/-! # Bounding crossings in an injectively read portion of a cleared strip -/

namespace GroupOptimization.GeneralDeltaIP.Strip

open Binary Replication Function
open scoped Classical

theorem widthRead : WidthRead := by
  intro I J _ _ U D p inj sub
  let q (j : J) : D := ⟨p j, sub (Set.mem_range_self j)⟩
  have iq : Injective q := fun _ _ eq ↦ inj (congrArg Subtype.val eq)
  let e := Equiv.ofInjective q iq
  have eq : copies U p = copies (project (project U D) (Set.range q)) e := by
    change copies U p = copies (copies (copies U (Subtype.val : D → I))
      (Subtype.val : Set.range q → D)) e
    rw [copies_comp, copies_comp]
    rfl
  rw [eq, linearWidth_equiv]
  exact linearWidth_project_le _ _

theorem fewCrossings : FewCrossings := by
  rintro I E J _ _ _ U S H V P w a b L K small ⟨p, inj, sub, graph⟩ mesh many
  by_contra! large
  have read := widthRead (Block.center U (H ∩ P)) (S ∪ leftOver H V P) p inj
    (sub.trans Set.subset_union_right)
  rw [graph] at read
  apply (Traversal.wide a b L K w mesh many large).not_ge
  apply read.trans
  unfold clear at small
  convert small using 2

end GroupOptimization.GeneralDeltaIP.Strip
