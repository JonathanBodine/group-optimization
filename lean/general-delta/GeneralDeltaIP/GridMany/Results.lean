import GeneralDeltaIP.GridMany.Split

/-! # Fully linked sets at unbounded width

In the absence of a fully linked set, recursively split every large
shore while keeping the order bound. Small shores can be split freely.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary
open scoped Classical

namespace Many

variable {E K : Type} [Field K] [Fintype E] {U : Submodule K (E → K)} {m : ℕ}

private theorem small (U : Submodule K (E → K)) (X : Set E) (size : X.ncard ≤ m) :
    Layout U m X := by
  induction X, Set.toFinite X using Set.Finite.induction_on with
  | empty => exact .leaf (by simp) (by simp)
  | @insert x X hx _ ih =>
    have left := (order_le U {x}).trans ((Set.ncard_le_ncard
      (Set.singleton_subset_iff.mpr (Set.mem_insert x X))).trans size)
    have right := ih ((Set.ncard_le_ncard (Set.subset_insert x X)).trans size)
    have top := (order_le U _).trans size
    rw [← Set.singleton_union] at top ⊢
    exact .fork (Set.disjoint_singleton_left.mpr hx) (.leaf (by simp) left) right top

theorem layout (no : ∀ T : Set E, Nat.card T = m → ¬ FullyLinked U T)
    (X : Set E) (bound : cutOrder U X ≤ m) : Layout U m X := by
  by_cases size : X.ncard ≤ m
  · exact small U X size
  obtain ⟨P,⟨a,ax,ap⟩,⟨b,bx,bp⟩,lc,rc⟩ := split no (lt_of_not_ge size) bound
  have smallerL : (X ∩ P).ncard < X.ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun le ↦ bp (le bx).2⟩
  have smallerR : (X ∩ Pᶜ).ncard < X.ncard :=
    Set.ncard_lt_ncard ⟨Set.inter_subset_left,fun le ↦ (le ax).2 ap⟩
  have left := layout no _ lc
  have right := layout no _ rc
  have dis : Disjoint (X ∩ P) (X ∩ Pᶜ) :=
    Set.disjoint_left.mpr fun _ h k ↦ k.2 h.2
  have eq : (X ∩ P) ∪ (X ∩ Pᶜ) = X := by
    rw [← Set.inter_union_distrib_left,Set.union_compl_self,Set.inter_univ]
  exact eq ▸ Layout.fork dis left right (by rw [eq]; exact bound)
termination_by X.ncard
decreasing_by all_goals assumption

end Many

theorem manyTerminals : ManyTerminals := by
  intro K E _ _ U m _ high
  by_contra! no
  exact high.not_ge (branchWidth_le_of_layout (Many.layout no Set.univ (by simp)))

end GroupOptimization.GeneralDeltaIP.Grid
