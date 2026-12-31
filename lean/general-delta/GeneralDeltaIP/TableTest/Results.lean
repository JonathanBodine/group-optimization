import GeneralDeltaChallenges.TableTest
import GeneralDeltaIP.TableRegion.Results

/-! # Checking a separated choice of marks by the two lists test -/

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open TableCluster

theorem testBound : TestBound := by
  intro F V W C _ _ T own ok deep near col k coloring test j A B H m allowed
  refine test A B H m ?_
  have marked : A ∪ B ⊆ ⋃ i, cluster F own ok near col j i := by
    refine Set.union_subset ?_ allowed.2.1
    intro e he
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp (allowed.1 he)
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have active (u : V) (hu : Sum.inr u ∈ A ∪ B) : own u ∈ used ok col j := by
    obtain ⟨_,v,hv,eq⟩ := Set.mem_iUnion.mp (marked hu)
    obtain rfl := Sum.inr.inj eq
    exact hv.1
  refine ⟨?_,?_,allowed.2.2.1,?_⟩
  · intro e he
    obtain ⟨i,⟨x,⟨hx,hd⟩,rfl⟩,u,⟨hu,eq⟩,rfl⟩ := Set.mem_iUnion₂.mp (allowed.1 he)
    exact ⟨u,⟨hu.1,x,hd,(sameCluster ok near col coloring j x (own u) hx hu).mp eq.symm⟩,rfl⟩
  · intro e he
    obtain ⟨_,u,hu,rfl⟩ := Set.mem_iUnion.mp (allowed.2.1 he)
    exact ⟨u,hu.1.1,rfl⟩
  intro u v hu hv adj
  have eq := (sameCluster ok near col coloring j (own u) (own v)
    (active u hu) (active v hv)).mpr adj
  have one := Set.ncard_le_one_iff_subsingleton.mp (allowed.2.2.2 (rep ok near col j (own v)))
  exact Sum.inr.inj (one ⟨hu,u,⟨active u hu,eq⟩,rfl⟩ ⟨hv,v,⟨active v hv,rfl⟩,rfl⟩)

end GroupOptimization.GeneralDeltaIP.TableRegion
