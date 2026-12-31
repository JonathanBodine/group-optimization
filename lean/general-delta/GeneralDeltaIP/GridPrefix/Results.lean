import GeneralDeltaIP.GridChain.Results
import GeneralDeltaIP.GridTight.Results
import GeneralDeltaIP.GridMany.Outside

/-! # A tight ordering, allowing isolated labels when the terminal sets are bases of the cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {S T X Y J C A B : Set E}
    {g h k n : ℕ}

theorem tightOrder : TightOrder := by
  intro E _ U S T k off con ext critical
  exact chainCuts U S T k off con ext (fun e he ↦ tightStep U S T k e off con he (critical e he))

theorem paddedOrder : PaddedOrder := by
  intro E _ U S T k off con size _ critical
  have eq : cutOrder U S = k :=
    le_antisymm ((Many.order_le U S).trans_eq size) (con S Set.Subset.rfl off)
  have tight : Tight U S T k S := ⟨Set.Subset.rfl,off,eq⟩
  rcases (S ∪ T)ᶜ.eq_empty_or_nonempty with empty|ext
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq' : prefixSet S T (fun _ ↦ 0) i = S :=
      Set.union_eq_self_of_subset_right fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq']
  apply chainCuts U S T k off con ext
  intro e he
  rcases critical e he with zero|bad
  · have dis : Disjoint (insert e S) T :=
      Set.disjoint_insert_left.mpr ⟨fun h ↦ he (.inr h),off⟩
    refine ⟨S,fun h ↦ he (.inl h),tight,Set.subset_insert _ _,dis,?_⟩
    have lo := con _ (Set.subset_insert e S) dis
    have hi := cutOrder_union_le U {e} S
    rw [Set.singleton_union] at hi
    omega
  exact tightStep U S T k e off con he bad

end GroupOptimization.GeneralDeltaIP.Grid
