import GeneralDeltaIP.DeviceRecord.Basic
import GeneralDeltaIP.PairGeneration.Results

/-! # Recording all exposed forms recovers the zero fiber exactly -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Matrix Function

theorem recordForms_of_parts (detect : Detection) : RecordForms := by
  intro E I M C _ _ _ _ t u R s g inputs cat
  have witness (j : M) : ∃ x, Gives R x (g j) := by
    have found := (cat.exactList (s j) (g j)).mpr ⟨j,rfl,rfl⟩
    obtain ⟨x,_,_,read⟩ := (detect R inputs.full _ _ found.1).mp found
    exact ⟨x,read⟩
  choose x read using witness
  let f := LinearMap.pi (fun j ↦ dotProductBilin (ZMod 2) (ZMod 2) (x j))
  have eq (v) (hv : v ∈ R) : f (phys E I v) = LinearMap.pi g (marks E I v) :=
    funext fun j ↦ read j v hv
  refine ⟨f,eq,le_antisymm ?_ ?_⟩
  · rintro _ ⟨⟨v,hv,rfl⟩,zero⟩
    have off := LinearMap.mem_ker.mp zero
    rw [eq v hv] at off
    have ann : dual (fiberZero R) ≤ LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2)
        (phys E I v)) := by
      refine (span_elementary _).trans (Submodule.span_le.mpr ?_)
      intro z hz
      have elem : Pair.Elementary (dual (fiberZero R)) z := hz
      obtain ⟨i,sub⟩ := elem.one_cell inputs.equations_independent
      obtain ⟨a,gives⟩ := givesForm R inputs.full z elem.1
      apply LinearMap.mem_ker.mpr
      change phys E I v ⬝ᵥ z = 0
      rw [dotProduct_comm,gives v hv]
      by_cases empty : a = 0
      · rw [empty,LinearMap.zero_apply]
      have found := (detect R inputs.full (t ⁻¹' {i}) a empty).mpr ⟨z,elem,sub,gives⟩
      obtain ⟨j,_,rfl⟩ := (cat.exactList i a).mp found
      exact congrFun off j
    rw [← dual_dual (fiberZero R)]
    refine mem_dual.mpr fun z hz ↦ ?_
    rw [dotProduct_comm]
    exact LinearMap.mem_ker.mp (ann hz)
  rintro _ ⟨v,⟨hv,hz⟩,rfl⟩
  refine ⟨⟨v,hv,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  rw [eq v hv,LinearMap.mem_ker.mp hz,map_zero]

end GroupOptimization.GeneralDeltaIP.Device
