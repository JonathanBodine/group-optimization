import GeneralDeltaChallenges.BrickSubdivide
import GeneralDeltaIP.BrickArray.Results
import GeneralDeltaIP.BrickLift.Results
import GeneralDeltaIP.BrickDetect.Results
import GeneralDeltaIP.PathRealize.Results

/-! # Reading a tangle from subdivided brick boundaries -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Relations Replication Subdivision

theorem expand : Expand := by
  intro E I _ m n h b d f inj shape size cover
  have meet (j k : Fin m × Fin n) (hit : (b j ∩ b k).Nonempty) :
      (expanded f b j ∩ expanded f b k).Nonempty := by
    obtain ⟨i,hj,hk⟩ := hit
    exact ⟨f ⟨i,0⟩,⟨⟨i,0⟩,hj,rfl⟩,⟨⟨i,0⟩,hk,rfl⟩⟩
  constructor
  · refine ⟨?_,fun i j l eq ↦ meet _ _ (shape.across i j l eq),
      fun i k j eq ↦ meet _ _ (shape.down i k j eq)⟩
    intro j
    obtain ⟨i,hi⟩ := shape.live j
    exact ⟨_,⟨i,0⟩,hi,rfl⟩
  refine ⟨fun i ↦ ⟨_,⟨i,0⟩,rfl,rfl⟩,?_,?_,?_⟩
  · intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
    obtain rfl := inj eq
    exact ne ((show v.1 = i from hu).symm.trans hv)
  · intro i
    obtain ⟨j,hj⟩ := cover i
    exact ⟨j,Set.image_mono (Set.preimage_mono (Set.singleton_subset_iff.mpr hj))⟩
  intro j
  refine (Set.ncard_le_ncard ?_).trans (size j)
  rintro i ⟨_,⟨u,hu,rfl⟩,v,hv,eq⟩
  obtain rfl := inj eq
  exact (show v.1 = i from hu) ▸ (show v.1 ∈ b j from hv)

theorem subdivide : Subdivide := by
  intro E I V C _ _ _ U a z d f m n h w b c inj eq shape size cover cycles hm hn pos large
  obtain ⟨arr,parts⟩ := expand m n h b d f inj shape size cover
  apply tangled U m n h w (strands f) (expanded f b) c arr parts _ hm hn pos large
  apply detect
  apply lift U (fun j ↦ Sigma.fst ⁻¹' b j) c f inj
  rw [eq]
  exact series _ _ b c Sigma.fst (fun i ↦ ⟨⟨i,0⟩,rfl⟩) (pathDual a z d) cycles

end GroupOptimization.GeneralDeltaIP.Brick
