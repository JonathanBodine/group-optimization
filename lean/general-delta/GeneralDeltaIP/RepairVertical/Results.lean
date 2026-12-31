import GeneralDeltaChallenges.RepairDisplay
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.PairGeneration.Pin
import GeneralDeltaIP.Binary.Metric

/-! # Removing the vertical kernel of a relation by pinning output coordinates -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Relations Block Binary
open scoped Classical

theorem pinMarks : PinMarks := by
  intro E M _ _ T A gen D
  have eq : attainable (center T (Sum.inr '' A)) D = center (attainable T D) A := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨pin,off⟩ := mem_cut.mp hx
      obtain ⟨mem,zero⟩ := mem_cut.mp pin
      exact mem_cut.mpr ⟨⟨x,mem_cut.mpr ⟨mem,off⟩,rfl⟩,fun i hi ↦ zero _ ⟨i,hi,rfl⟩⟩
    intro hy
    obtain ⟨⟨x,hx,rfl⟩,zero⟩ := mem_cut.mp hy
    obtain ⟨mem,off⟩ := mem_cut.mp hx
    refine ⟨x,mem_cut.mpr ⟨mem_cut.mpr ⟨mem,?_⟩,off⟩,rfl⟩
    rintro _ ⟨i,hi,rfl⟩
    exact zero i hi
  rw [eq]
  exact pinOutputs _ A (gen D)

theorem clearVertical : ClearVertical := by
  intro E M _ _ T R k inj dist gen
  let W := R ⊓ LinearMap.ker (phys E M)
  -- The vertical kernel is disjoint from the common part of the two relations.
  have small : finrank (ZMod 2) W ≤ k := by
    have dis : (T ⊓ R) ⊓ W = ⊥ := by
      apply eq_bot_iff.mpr
      rintro x ⟨⟨ht,_⟩,_,hx⟩
      exact inj ht T.zero_mem ((LinearMap.mem_ker.mp hx).trans (map_zero _).symm)
    have sub : (T ⊓ R) ⊔ W ≤ R := sup_le inf_le_right inf_le_left
    have low := (Submodule.finrank_mono sub).trans ((distance_le_iff T R).mp dist).2
    have rank := Submodule.finrank_sup_add_finrank_inf_eq (T ⊓ R) W
    rw [dis,finrank_bot,add_zero] at rank
    exact Nat.le_of_add_le_add_left (rank.symm.le.trans low)
  have detect : sees W (output E M) := by
    intro x hx zero
    funext i
    cases i with
    | inl e => exact congrFun (LinearMap.mem_ker.mp hx.2) e
    | inr m => exact zero _ ⟨m,rfl⟩
  obtain ⟨B,inside,basis,card⟩ := chartOn W _ detect
  let Q := center R B
  have sub : Q ≤ R := cut_le _ _
  refine ⟨Q,sub,?_,?_,?_,?_,?_⟩
  · intro x hx y hy eq
    have diff : x - y ∈ W := ⟨R.sub_mem (sub hx) (sub hy),
      LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩
    exact sub_eq_zero.mp (basis.1 _ diff (mem_cut.mp (Q.sub_mem hx hy)).2)
  · have image : Sum.inr '' (Sum.inr ⁻¹' B) = B := Set.image_preimage_eq_of_subset inside
    have pair := pinMarks R (Sum.inr ⁻¹' B) gen
    rwa [image] at pair
  · refine le_antisymm (Submodule.map_mono sub) ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,matchB⟩ := basis.2 x
    refine ⟨x-y,mem_cut.mpr ⟨R.sub_mem hx hy.1,
      fun i hi ↦ sub_eq_zero.mpr (matchB i hi).symm⟩,?_⟩
    rw [map_sub,LinearMap.mem_ker.mp hy.2,sub_zero]
  · refine le_antisymm (Submodule.map_mono (inf_le_inf sub le_rfl)) ?_
    rintro _ ⟨x,⟨hx,hz⟩,rfl⟩
    refine ⟨x,⟨mem_cut.mpr ⟨hx,?_⟩,hz⟩,rfl⟩
    intro i hi
    obtain ⟨j,rfl⟩ := inside hi
    exact congrFun (LinearMap.mem_ker.mp hz) j
  rw [distance_comm,distance_of_le sub,Nat.sub_le_iff_le_add,add_comm k]
  exact (sectionRank R B).trans (Nat.add_le_add_left (card.le.trans small) _)

end GroupOptimization.GeneralDeltaIP.PairRepair
