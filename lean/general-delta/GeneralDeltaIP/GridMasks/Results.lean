import GeneralDeltaIP.GridMasks.Used
import GeneralDeltaIP.GridCellDensity.Results
import GeneralDeltaIP.GridAvoidChoice.Results
import GeneralDeltaIP.GridInvisible.Results

/-! # Small cell partitions and simultaneous visibility

For fixed other circuits the density bound limits the number of
forbidden extensions. Once these have been avoided, the invisible
columns at both ends together cannot exhaust a pair's list.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

theorem masksSmall : MasksSmall := by
  intro n a c m sparse
  let d := a * (m*m*c)
  refine ⟨m*(m+d)+1,?_⟩
  intro E _ U P L M exc dir assign desc many
  let bad (S : Set (Set E)) := {C ∈ P | a < (patternsAt M (used L S) C).ncard}
  have small (S : Set (Set E)) (sub : S ⊆ P) (few : S.ncard ≤ m) : (bad S).ncard ≤ d :=
    (cellDensity n a sparse U P _ M exc dir (desc.subset (used_mono L sub))).trans
      (Nat.mul_le_mul_left a (Masks.used_bound assign sub few))
  obtain ⟨Q,inc,num,ok⟩ := avoidChoice P bad m d small many
  exact ⟨Q,inc,num,fun C hc ↦ le_of_not_gt fun lt ↦ ok C hc ⟨inc hc,lt⟩⟩

theorem seeBoth : SeeBoth := by
  intro E _ U P Q L M a c assign desc sub few large C hc D hd ne
  have pair : (C,D) ∈ tests P := ⟨sub hc,sub hd,ne⟩
  have cols := assign.cols _ pair
  have inc : L (C,D) ⊆ used L P :=
    Set.subset_sUnion_of_mem (Set.mem_image_of_mem L pair)
  let bad (A : Set E) := {e ∈ L (C,D) | ¬ Visible M (nonincident L Q A) A e}
  have size (A : Set E) (ha : A ∈ Q)
      (ind : Mark.rk (Block.center U ((⋃₀ P) \ A)) (L (C,D)) = (L (C,D)).ncard) :
      (bad A).ncard ≤ 2^a :=
    (invisibleCount U _ A _ (nonincident L Q A) M (Set.subset_sUnion_of_mem (sub ha))
      (desc.subset inc) ind).trans (Nat.pow_le_pow_right (by decide) (few A ha))
  have low := (Set.ncard_union_le (bad C) (bad D)).trans
    (Nat.add_le_add (size C hc cols.first) (size D hd cols.last))
  have miss : ¬ L (C,D) ⊆ bad C ∪ bad D := by
    intro cover
    have limit := (Set.ncard_le_ncard cover).trans low
    rw [assign.size _ pair,← two_mul] at limit
    exact large.not_ge limit
  obtain ⟨e,he,out⟩ := Set.not_subset.mp miss
  exact ⟨e,he,by_contra fun fail ↦ out (.inl ⟨he,fail⟩),
    by_contra fun fail ↦ out (.inr ⟨he,fail⟩)⟩

end GroupOptimization.GeneralDeltaIP.Grid
