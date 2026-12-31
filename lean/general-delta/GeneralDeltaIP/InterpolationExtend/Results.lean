import GeneralDeltaChallenges.InterpolationParity
import GeneralDeltaIP.RepairRows.Results

/-! # Realizing arbitrary physical pins by a subset of chart rows -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair Block Binary Module
open scoped Classical

theorem extendTest : ExtendTest := by
  intro J _ W F
  obtain ⟨A, sub, _, same, rank⟩ := Grid.rank_extend W ∅ F
  have empty : onto W ∅ := fun y ↦ ⟨0, W.zero_mem, by simp⟩
  simp only [Set.empty_union] at same rank
  simp only [Mark.rk, (rankRules W ∅).2.1.mp empty, Set.ncard_empty,
    zero_add] at same rank
  have pins : center W F = center W A := by
    apply Submodule.eq_of_le_of_finrank_eq (cut_sub le_rfl sub)
    have first := (rankRules W F).2.2
    have second := (rankRules W A).2.2
    omega
  have full : sees W (A ∪ Set.univ) :=
    fun x _ zero ↦ funext fun i ↦ zero i (.inr (Set.mem_univ i))
  obtain ⟨R, _, apart, base⟩ := thinList W A Set.univ ((rankRules W A).2.1.mpr rank) full
  choose! v mem unit using (onUnits W (A ∪ R)).mp base.2
  have idRows : IdentityRows W (A ∪ R) v := ⟨base, fun i hi ↦ ⟨mem i hi, unit i hi⟩⟩
  have diff : (A ∪ R) \ R = A := by
    ext i
    exact ⟨fun h ↦ h.1.resolve_right h.2,
      fun hi ↦ ⟨.inl hi, Set.disjoint_left.mp apart hi⟩⟩
  refine ⟨A ∪ R, R, v, idRows, Set.subset_union_right, ?_⟩
  rw [(rowsSection W _ v idRows R Set.subset_union_right).1, diff, pins]

theorem forestPins_of_laminar (lp : LaminarPairs) : ForestPins := by
  intro I J _ _ W H k all F
  obtain ⟨D, R, v, base, sub, pins⟩ := extendTest W F
  have image : (center W F).map H = rows (H ∘ v) R := by
    rw [pins, rows, rows, Submodule.map_span, Set.image_image, Function.comp_def]
  rw [image]
  obtain ⟨g, nested, bound⟩ := all D base.1 v base
  apply lp (H ∘ v) R k
  refine ⟨g, fun i hi j hj ↦ nested i (sub hi) j (sub hj), ?_⟩
  exact (Submodule.finrank_mono (Submodule.span_mono (Set.image_mono sub))).trans bound

end GroupOptimization.GeneralDeltaIP.Interpolation
