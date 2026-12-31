import GeneralDeltaChallenges.GridSample
import GeneralDeltaIP.GridFree.Results
import GeneralDeltaIP.GridMaximum.Results
import GeneralDeltaIP.GridCapacity.Results
import GeneralDeltaIP.GridOrdered.Basic

/-! # Links of bounded size which survive external deletions -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Sample

variable {E : Type} [Fintype E] {U : Space E} {S T J D : Set E}

theorem retained (U : Space E) (dis : Disjoint S D) : rk (free U D) S = rk U S := by
  have eq : S \ D = S := Set.Subset.antisymm Set.sdiff_subset fun i hi ↦
    ⟨hi,Set.disjoint_left.mp dis hi⟩
  rw [freeRank,eq,Set.disjoint_iff_inter_eq_empty.mp dis,Set.ncard_empty,add_zero]

theorem retained_pin (U : Space E) (dis : Disjoint (S ∪ J) D) :
    rk (center (free U D) J) S = rk (center U J) S := by
  have l := Outside.pin_rank (free U D) J S
  have r := Outside.pin_rank U J S
  rw [retained U dis,retained U (dis.mono_left Set.subset_union_right)] at l
  omega

theorem retained_capacity (U : Space E) (dis : Disjoint (S ∪ T ∪ J) D) :
    capacity (free U D) S T J = capacity U S T J := by
  have left : Disjoint (S ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_left)
  have right : Disjoint (T ∪ J) D :=
    dis.mono_left (Set.union_subset_union_left _ Set.subset_union_right)
  rw [capacity,overlap,retained_pin U left,retained_pin U right,retained_pin U dis]
  rfl

theorem capacity_le (U : Space E) (S T J : Set E) : capacity U S T J ≤ S.ncard := by
  rw [capacity,overlap_comm]
  exact (overlap_right _ _ _).trans (Capacity.card _ _)

end Sample

theorem shortLink : ShortLink := by
  intro E _ U S T p d h trim size dis con
  obtain ⟨J,link,cap⟩ := maximumLink U S T p dis con
  have exactCap := le_antisymm ((Sample.capacity_le U S T J).trans_eq size) cap
  have null : nullity (center U (S ∪ T)) J ≤ p := by
    rw [link.formula] at exactCap
    omega
  obtain ⟨Y,sub,small,bound⟩ := trim (S ∪ T) J link.off
  refine ⟨Y,small.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) null)),?_⟩
  intro D away A sa at'
  have low := connects_capacity (free U D) S T Y A sa at'
  rw [Sample.retained_capacity U away,(link.subset sub).formula] at low
  rw [link.formula] at cap
  omega

end GroupOptimization.GeneralDeltaIP.Grid
