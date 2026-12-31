import GeneralDeltaIP.TangleClosure.Cut

/-! # Closure under cuts within the tangle budget

Two small shores cannot cover because the third shore may repeat one
of them. A subset or a union must then be small whenever the alternative
orientation would yield a forbidden cover.
-/

namespace GroupOptimization.GeneralDeltaIP.Flag

open Binary

namespace Tangle

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {L : ℕ}
    {P : Set ι → Prop} (h : Tangle U L P) {X Y : Set ι}

include h

theorem not_compl (hx : cutOrder U X ≤ L) (px : P X) : ¬ P Xᶜ :=
  (h.orient X hx).mp px

theorem no_cover (hx : cutOrder U X ≤ L) (hy : cutOrder U Y ≤ L)
    (px : P X) (py : P Y) : X ∪ Y ≠ Set.univ := by
  intro cover
  exact h.avoid X Y Y hx hy hy px py py (by rw [cover,Set.univ_union])

theorem subset (hx : cutOrder U X ≤ L) (px : P X) (sub : Y ⊆ X)
    (hy : cutOrder U Y ≤ L) : P Y := by
  refine (h.orient Y hy).mpr fun py ↦ h.no_cover hx (by simpa using hy) px py ?_
  exact Set.eq_univ_of_forall fun i ↦ by
    by_cases hi : i ∈ Y
    · exact Or.inl (sub hi)
    exact Or.inr hi

theorem inter (hx : cutOrder U X ≤ L) (px : P X)
    (bound : cutOrder U (X ∩ Y) ≤ L) : P (X ∩ Y) :=
  h.subset hx px Set.inter_subset_left bound

theorem diff (hx : cutOrder U X ≤ L) (px : P X)
    (bound : cutOrder U (X \ Y) ≤ L) : P (X \ Y) :=
  h.subset hx px Set.sdiff_subset bound

theorem union (hx : cutOrder U X ≤ L) (hy : cutOrder U Y ≤ L)
    (px : P X) (py : P Y) (bound : cutOrder U (X ∪ Y) ≤ L) : P (X ∪ Y) := by
  refine (h.orient _ bound).mpr fun pn ↦ ?_
  exact h.avoid X Y (X ∪ Y)ᶜ hx hy (by rw [cutOrder_compl]; exact bound)
    px py pn (Set.union_compl_self _)

variable [Fintype ι]

theorem not_univ : ¬ P Set.univ :=
  fun p ↦ h.no_cover (by simp) (by simp) p p (by simp)

theorem empty : P ∅ :=
  (h.orient ∅ (by simp)).mpr (by simpa using h.not_univ)

end Tangle

theorem tangleClosure : TangleClosure := by
  intro ι _ U L P h
  refine ⟨h.empty,h.not_univ,?_⟩
  intro X Y hx px
  exact ⟨h.not_compl hx px,h.subset hx px,h.inter hx px,h.diff hx px,
    fun hy py ↦ ⟨h.no_cover hx hy px py,h.union hx hy px py⟩⟩

end GroupOptimization.GeneralDeltaIP.Flag
