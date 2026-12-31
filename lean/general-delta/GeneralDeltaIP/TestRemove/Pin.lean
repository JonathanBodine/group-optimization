import GeneralDeltaChallenges.RelationBlocks
import GeneralDeltaIP.GroupLiteral.Basic
import GeneralDeltaIP.PairGeneration.Pin

/-! # Pinning one block parity in a space containing all its pairs -/

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Function Wing Block
open scoped Classical

theorem pinBlock : PinBlock := by
  intro M _ U F gen pairs
  let V := U ⊓ LinearMap.ker (parity F)
  let W := Submodule.span (ZMod 2) (light V)
  have le : center U F ≤ V := by
    intro x hx
    obtain ⟨hu,zero⟩ := mem_center_iff.mp hx
    refine ⟨hu,LinearMap.mem_ker.mpr ?_⟩
    exact sum_eq_zero fun i hi ↦ zero i (Set.mem_toFinset.mp hi)
  have pinned : center U F ≤ W :=
    (pinOutputs U F gen).trans (Submodule.span_mono fun x hx ↦ ⟨le hx.1,hx.2⟩)
  intro x hx
  change x ∈ W
  rcases F.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · exact pinned (mem_center_iff.mpr ⟨hx.1,by simp [empty]⟩)
  -- Move every bit of F to a. Their sum at a is zero.
  let y := ∑ m ∈ F.toFinset, x m • pair m a
  have yw : y ∈ W := by
    refine W.sum_mem fun m hm ↦ W.smul_mem _ (Submodule.subset_span ?_)
    have hit := Set.mem_toFinset.mp hm
    refine ⟨⟨pairs m hit a ha,LinearMap.mem_ker.mpr (parity_pair_zero.mpr
      (iff_of_true hit ha))⟩,?_⟩
    by_cases eq : m = a
    · simp [eq,self_pair,wt]
    rw [wt,support_pair eq,Set.ncard_pair eq]
  have yu : y ∈ U :=
    U.sum_mem fun m hm ↦ U.smul_mem _ (pairs m (Set.mem_toFinset.mp hm) a ha)
  have diff : x-y ∈ center U F := by
    refine mem_center_iff.mpr ⟨U.sub_mem hx.1 yu,?_⟩
    intro j hj
    have zero : ∑ m ∈ F.toFinset, x m = 0 := LinearMap.mem_ker.mp hx.2
    rw [Pi.sub_apply,sub_eq_zero]
    simp only [y,pair,smul_add,sum_add_distrib,← sum_smul,zero,zero_smul,add_zero,
      Finset.sum_apply,Pi.smul_apply]
    rw [sum_eq_single_of_mem j (Set.mem_toFinset.mpr hj)]
    · simp
    intro m _ ne
    rw [Pi.single_eq_of_ne ne.symm,smul_zero]
  exact sub_add_cancel x y ▸ W.add_mem (pinned diff) yw

end GroupOptimization.GeneralDeltaIP.Relations
