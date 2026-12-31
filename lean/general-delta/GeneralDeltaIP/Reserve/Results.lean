import GeneralDeltaIP.Reserve.Layers
import GeneralDeltaIP.Reserve.Choices

/-! # A uniform reservation for all admissible label choices

Take as many layers as the order of the group. The private subgroups
of the remaining indices generate H. Each of these subgroups occurs
in every layer, so every layer permits differences generating H.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Reserve

theorem reserve : Reserve := by
  intro G I _ _ _ _ D
  obtain ⟨L, pw, small, reps⟩ := layers D (Fintype.card G)
  let R := univ.biUnion L
  let H := ⨆ i, ⨆ (_ : i ∉ R), D i
  refine ⟨R, H, ?_, ?_, ?_⟩
  · have bound := card_biUnion_le_card_mul univ L (2^(Fintype.card G)) (fun j _ ↦ small j)
    simpa using bound
  · exact fun i hi ↦ le_iSup_of_le i (le_iSup_of_le hi le_rfl)
  intro A a ha gen d hd
  apply correct_layers L pw H A a ha _ d hd
  intro j
  apply iSup_le
  intro i
  apply iSup_le
  intro hi
  obtain ⟨r, hr, eq⟩ := reps i hi j
  have sub : L j ⊆ R := fun _ hu ↦ mem_biUnion.mpr ⟨j, mem_univ _, hu⟩
  rw [eq]
  exact (gen r (sub hr)).trans (generated_sum A a (L j) (fun l hl ↦ ha l (sub hl)) hr)

end GroupOptimization.GeneralDeltaIP.Packing
