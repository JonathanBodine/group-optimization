import GeneralDeltaChallenges.DeviceInputs
import GeneralDeltaIP.DeviceWords.Basic
import GeneralDeltaIP.PairGeneration.Results

/-! # Elementary tests for pinning physical labels in a relation -/

namespace GroupOptimization.GeneralDeltaIP.Device

open Binary Relations Block Function
open scoped Classical

variable {E I : Type} [Fintype E] {R : Relations.Rel E I} {P : Set E}
    {v : Bits (E ⊕ I)} {a : Form I}

namespace Detection

/-- Two physical lifts of the same input differ by a zero-fibre word.
Thus the equations supported on the pins vanish on every lift once
one of the lifts vanishes there. -/
theorem test (hv : v ∈ R) (mem : marks E I v ∈ attainable R P)
    {x : Bits E} (hx : x ∈ dual (fiberZero R)) (sub : support x ⊆ P) :
    x ⬝ᵥ phys E I v = 0 := by
  obtain ⟨w,hw,eq⟩ := mem
  obtain ⟨hr,off⟩ := Wing.mem_center_iff.mp hw
  have diff : phys E I (v-w) ∈ fiberZero R :=
    ⟨_,⟨R.sub_mem hv hr,LinearMap.mem_ker.mpr (by rw [map_sub,eq,sub_self])⟩,rfl⟩
  have zero : x ⬝ᵥ phys E I w = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · rw [hi,zero_mul]
    have h : phys E I w i = 0 := off _ ⟨i,sub hi,rfl⟩
    rw [h,mul_zero]
  have h := mem_dual.mp hx _ diff
  rwa [dotProduct_comm,map_sub,dotProduct_sub,zero,sub_zero] at h

/-- Vanishing of all elementary tests makes the physical restriction
the restriction of a zero-fibre word. Subtracting it preserves the input. -/
theorem lift (hv : v ∈ R)
    (zero : ∀ x, Pair.Elementary (dual (fiberZero R)) x → support x ⊆ P →
      x ⬝ᵥ phys E I v = 0) :
    marks E I v ∈ attainable R P := by
  let y := phys E I v
  have orth : Pair.onSet (dual (fiberZero R)) P ≤
      LinearMap.ker (dotProductBilin (ZMod 2) (ZMod 2) y) := by
    refine (span_elementary _).trans (Submodule.span_le.mpr fun x hx ↦ ?_)
    change phys E I v ⬝ᵥ x = 0
    rw [dotProduct_comm]
    exact zero _ (Pair.elementary_of_onSet hx) (Pair.mem_onSet.mp hx.1).2
  have mem : P.indicator y ∈ Block.keep (fiberZero R) P := by
    rw [← dual_dual (Block.keep _ P),mem_dual]
    intro u hu
    have d : P.indicator u ∈ dual (fiberZero R) := by
      refine mem_dual.mpr fun z hz ↦ ?_
      rw [Words.dot]
      exact mem_dual.mp hu _ (Wing.mem_keep_iff.mpr ⟨z,hz,rfl⟩)
    rw [Words.dot,dotProduct_comm]
    exact orth (Pair.mem_onSet.mpr ⟨d,Set.support_indicator_subset⟩)
  obtain ⟨_,⟨w,hw,rfl⟩,eq⟩ := Wing.mem_keep_iff.mp mem
  refine ⟨v-w,Wing.mem_center_iff.mpr ⟨R.sub_mem hv hw.1,?_⟩,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    change phys E I v i - phys E I w i = 0
    exact sub_eq_zero.mpr (by simpa only [Set.indicator_of_mem hi,y] using congrFun eq.symm i)
  rw [map_sub,LinearMap.mem_ker.mp hw.2,sub_zero]

end Detection

end GroupOptimization.GeneralDeltaIP.Device
