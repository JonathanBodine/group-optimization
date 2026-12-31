import GeneralDeltaChallenges.PortCoefficients
import GeneralDeltaIP.PortReadBlock.Results

/-! # Reconstructing a fitted space from its port coefficients -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open PortMinor

variable {K : Type} [Field K] {I Y : Type} {E : I → Type} [∀ i, Fintype (E i)]
    {p : I → ℕ} {D : Boards E p}

theorem residual (valid : ∀ i, (D i).Valid) {L : Submodule K (Labels E Y → K)}
    (fit : fits K D L) {z} (hz : z ∈ L) :
    z - install K D (pull K D z) ∈ core K D := by
  refine ⟨fun y ↦ sub_self (z (.inr y)),fun i ↦ ?_⟩
  exact readBlock (valid i) _ (fit.2 z hz i)

private theorem pull_admissible (valid : ∀ i, (D i).Valid) (z : Labels E Y → K) :
    admissible K D (pull K D z) := by
  intro i
  refine ⟨rfl,?_,?_⟩
  · intro ha
    have hx : (D i).x = 0 := ((valid i).left.resolve_right (by simp [ha])).2
    simp [pull,hx]
  intro hb
  have hy : (D i).y = 0 := ((valid i).right.resolve_right (by simp [hb])).2
  simp [pull,hy]

theorem roundTrip : RoundTrip := by
  intro K _ I Y _ _ E _ p D valid L fit
  constructor
  · rintro _ ⟨z,_,rfl⟩
    exact pull_admissible valid z
  apply le_antisymm
  · refine sup_le fit.1 ?_
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    simpa only [sub_sub_cancel] using L.sub_mem hz (fit.1 (residual valid fit hz))
  intro z hz
  exact Submodule.mem_sup.mpr ⟨_,residual valid fit hz,_,⟨_,⟨z,hz,rfl⟩,rfl⟩,sub_add_cancel _ _⟩

end GroupOptimization.GeneralDeltaIP.PortMap
