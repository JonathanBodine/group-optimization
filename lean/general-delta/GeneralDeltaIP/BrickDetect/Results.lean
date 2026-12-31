import GeneralDeltaChallenges.BrickCycles
import GeneralDeltaIP.MarkDualPanel.Results
import GeneralDeltaIP.DeviceWords.Basic

/-! # Detecting a mixed brick while vanishing on the others of its color -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Block Relations Function
open scoped Classical

theorem detect : Detect := by
  intro E J C _ U b c cycles S j mixedJ
  let z := (b j).indicator (1 : Bits E)
  let H := zone b c (c j) \ b j
  have sub : support z ⊆ b j := by
    intro e he
    exact not_not.mp fun out ↦ he (Set.indicator_of_notMem out _)
  have missing : S.indicator z ∉ dual (center U H) := by
    intro mem
    obtain ⟨y,hy,same⟩ := Mark.PanelDuality.dual_center.mp mem
    have confined : support y ⊆ zone b c (c j) := by
      intro e he
      by_contra out
      have off : e ∉ b j := fun h ↦ out ⟨j,rfl,h⟩
      apply he
      rw [same e (fun h ↦ out h.1)]
      by_cases hs : e ∈ S <;> simp [hs,z,off]
    obtain ⟨e,he,out⟩ := Set.not_subset.mp mixedJ.1
    obtain ⟨f,hf,inside⟩ := Set.not_subset.mp mixedJ.2
    have eq := cycles.flat j y hy confined e he f hf
    rw [same e (fun h ↦ h.2 he),same f (fun h ↦ h.2 hf)] at eq
    simp [out,show f ∈ S from not_not.mp inside,z,hf] at eq
  rw [mem_dual] at missing
  push Not at missing
  obtain ⟨x,hx,ne⟩ := missing
  obtain ⟨mem,zero⟩ := Wing.mem_center_iff.mp hx
  refine ⟨z,cycles.sum j,sub,x,mem,?_,?_⟩
  · rw [Device.Words.dot,dotProduct_comm]
    exact (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) _ ne
  intro l same diff e he
  exact zero e ⟨⟨l,same,he⟩,Set.disjoint_left.mp (cycles.apart l j diff same) he⟩

end GroupOptimization.GeneralDeltaIP.Brick
