import GeneralDeltaChallenges.SwitchSeparated
import GeneralDeltaIP.SwitchColumns.Results
import GeneralDeltaIP.SwitchStar.Results

/-! # Bounding a movable part of the second witness set -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Matrix Function
open scoped Classical

theorem insideBound : InsideBound := by
  intro m h n limit I E V _ _ _ a z A X Y Z even exclude left right size dis sub mobile
  obtain ⟨f,inj,ind⟩ := basisColumns A Y (Subtype.val : Z → V) right size
    Subtype.val_injective (by rwa [Subtype.range_coe])
  let M : Matrix Z Z (ZMod 2) := Matrix.of (restrictions (A ∘ f) Z)
  have cols : LinearIndependent (ZMod 2) M.col := ind
  have rows : LinearIndependent (ZMod 2) M.row := by
    rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,
      ← rank_eq_finrank_span_row,rank_eq_finrank_span_cols,finrank_span_eq_card cols]
  have rich : Rich (A ∘ f) (X ∪ Z) :=
    ⟨X,Z,Set.subset_union_left,Set.subset_union_right,dis.mono_right sub,
      left.injective.comp inj,rows.injective⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  exact limit a z (A ∘ f) _ (fun j ↦ even (f j)) mobile
    (fun minor ↦ exclude ((rowMinor a z A f inj).trans minor)) rich

end GroupOptimization.GeneralDeltaIP.Switch
