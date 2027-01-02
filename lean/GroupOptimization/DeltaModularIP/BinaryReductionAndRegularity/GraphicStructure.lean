import Challenges.DeltaModularIP.Shared.Matroids
import Challenges.DeltaModularIP.Shared.ReadoutBounds
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.CoordinateMinors
import GroupOptimization.DeltaModularIP.Shared.Focus.Graph

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Theorem 6.6 (Graphic structure under a small-side designation). In one polarity
of the nearby regular space, take disjoint small sets of the indicated orders.
The elementary tests orthogonal to their sections read exactly a graph cut space.
The indexing type may be empty. -/
theorem graphicStructure [Nonempty E] (V V' : BinarySpace E) (t w : ℕ)
    (regular : Regular V') (close : dist V V' ≤ t) (hw : 2 * t + 10 < w)
    (small : Set E → Prop) (designation : SmallSideDesignation V w small) :
    ∃ (V'' : BinarySpace E) (I : Type) (_ : Fintype I) (S : I → Set E) (A : BinarySpace E),
      (V'' = V' ∨ V'' = dual V') ∧ Pairwise (Disjoint on S) ∧
      (∀ i, small (S i) ∧ conn V' (S i) ≤ 2 ∧ conn V (S i) ≤ 2 * t + 2) ∧
      SectionSum V'' S A ∧ GraphicReadings V'' A := by
  have tan : Flag.Tangle V (2 * t + 10) small := by
    refine ⟨fun S h ↦ designation.orient S ?_,
      fun X Y Z _ _ _ ↦ designation.avoid X Y Z, fun e ↦ designation.single e ?_⟩
    · rw [conn_eq]
      exact lt_of_le_of_lt h hw
    · rw [conn_eq]
      have h := Binary.cutOrder_le_card V {e}
      simp only [Fintype.card_unique] at h
      omega
  obtain ⟨W, I, _, p, pol, hr, hv, graph⟩ := Focus.graphicList V V' t small regular close tan
  refine ⟨W, I, inferInstance, Block.fiber p, Focus.pieces W p, pol, ?_, ?_, ?_, graph⟩
  · intro i j ne
    exact Set.disjoint_left.mpr fun _ hi hj ↦ ne ((show p _ = i from hi).symm.trans hj)
  · intro i
    rw [conn_eq, conn_eq]
    exact ⟨(hr i).2, (hr i).1, (hv i).1⟩
  · intro x
    rw [Focus.pieceMembership W p x]
    exact ⟨fun h ↦ ⟨fun e _ ↦ Set.mem_iUnion.mpr ⟨p e, rfl⟩, h⟩, And.right⟩

end GroupOptimization.DeltaModularIP
end
