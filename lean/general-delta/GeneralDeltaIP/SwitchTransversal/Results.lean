import GeneralDeltaChallenges.SwitchTriangle
import GeneralDeltaIP.SwitchReduce.Results

/-! # Independent representatives of disjoint pairs -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Module

theorem transversal : Transversal := by
  intro V J _ _ W x ind hit
  have pick (i : J) : ∃ d : Bool → ZMod 2, (∃ b, d b = 1) ∧
      (∑ b, d b • x (i,b)) ∈ W := by
    rcases hit i with h|h|h
    · exact ⟨Pi.single false 1,⟨false,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    · exact ⟨Pi.single true 1,⟨true,by simp⟩,by simpa [Fintype.sum_bool] using h⟩
    exact ⟨1,⟨false,rfl⟩,by simpa [Fintype.sum_bool,add_comm] using h⟩
  choose d live mem using pick
  let y (i : J) : W := ⟨_,mem i⟩
  have independent : LinearIndependent (ZMod 2) y := by
    refine Fintype.linearIndependent_iff.mpr fun c zero i ↦ ?_
    have h : ∑ t : J × Bool, (c t.1 * d t.1 t.2) • x t = 0 := by
      have eq := congrArg W.subtype zero
      rw [Fintype.sum_prod_type]
      simpa only [map_sum,map_smul,map_zero,y,Submodule.subtype_apply,
        Finset.smul_sum,mul_smul] using eq
    obtain ⟨b,hb⟩ := live i
    have van := Fintype.linearIndependent_iff.mp ind (fun t ↦ c t.1 * d t.1 t.2) h (i,b)
    simpa [hb] using van
  exact independent.fintype_card_le_finrank

theorem triangleCount : TriangleCount := by
  intro V J _ _ U x ind sparse
  obtain ⟨W,bound,hit⟩ := reduceTriangle U
  refine (transversal W x ind ?_).trans bound
  intro i
  obtain ⟨a,b,c⟩ := sparse i
  exact hit _ _ a b c

end GroupOptimization.GeneralDeltaIP.Switch
