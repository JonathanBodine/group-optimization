import GeneralDeltaChallenges.ExchangePins
import GeneralDeltaIP.Binary.Metric

/-! # Supplementing the tested marks by physical coordinates -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Module Binary

/-- As long as some word survives, pin one physical coordinate where it
is nonzero. The remaining subspace has strictly smaller dimension. -/
private theorem kill {F V : Type} [Fintype F] [Fintype V]
    (U : Submodule ℚ (F ⊕ V → ℚ)) (inj : Set.InjOn (side F V ℚ) ↑U) :
    ∃ J : Set F, J.ncard ≤ finrank ℚ U ∧
      ∀ w ∈ U, (∀ i ∈ J, w (.inl i) = 0) → w = 0 := by
  induction dim : finrank ℚ U using Nat.strong_induction_on generalizing U with
  | ind n ih =>
    by_cases live : ∃ w ∈ U, ∃ i, w (.inl i) ≠ 0
    · obtain ⟨w,hw,i,hi⟩ := live
      let W := U ⊓ LinearMap.ker (LinearMap.proj (Sum.inl i))
      have sub : W ≤ U := inf_le_left
      have drop : finrank ℚ W < n := by
        by_contra! le
        have eq := Submodule.eq_of_le_of_finrank_le sub (dim.trans_le le)
        have mem : w ∈ W := eq.symm ▸ hw
        exact hi (LinearMap.mem_ker.mp mem.2)
      obtain ⟨J,few,done⟩ := ih _ drop W (inj.mono sub) rfl
      refine ⟨insert i J, (Set.ncard_insert_le ..).trans (by omega), ?_⟩
      intro x hx zero
      exact done x ⟨hx,LinearMap.mem_ker.mpr (zero i (Set.mem_insert _ _))⟩
        (fun j hj ↦ zero j (Set.mem_insert_of_mem _ hj))
    refine ⟨∅,by simp,?_⟩
    intro w hw _
    apply inj hw U.zero_mem
    funext i
    exact not_not.mp fun ne ↦ live ⟨w,hw,i,ne⟩

theorem extraPins : ExtraPins := by
  intro F V _ _ R B inj
  let f := restrictCoords ℚ ((Sum.inr : V → F ⊕ V) '' B)
  let K := R ⊓ LinearMap.ker f
  have rank : finrank ℚ (project R (Sum.inr '' B)) + finrank ℚ K = finrank ℚ R :=
    finrank_map_add_finrank_inf_ker R f
  obtain ⟨J,few,done⟩ := kill K (inj.mono (show K ≤ R from inf_le_left))
  refine ⟨J,by omega,?_⟩
  rintro w ⟨hw,pins⟩ marks
  refine done w ⟨hw,LinearMap.mem_ker.mpr ?_⟩ ?_
  · funext j
    rcases j with ⟨_,v,hv,rfl⟩
    exact marks v hv
  intro i hi
  exact congrFun (LinearMap.mem_ker.mp pins) ⟨_,i,hi,rfl⟩

end GroupOptimization.GeneralDeltaIP.PathExchange
