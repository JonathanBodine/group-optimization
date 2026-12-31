import GeneralDeltaIP.CliqueWordPlane.Basic

/-! # Dimension and elementary words in a crossing plane -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Function Block Module
open scoped Classical

namespace WordPlane

variable {E : Type} {X : Space E} {w z : Bits E}

theorem rank [Fintype E] (hw : Pair.Elementary X w) (hz : CrossesWord X w z) :
    finrank (ZMod 2) (center X (support w ∪ support z)ᶜ) = 2 := by
  let Y := center X (support w ∪ support z)ᶜ
  have wm : w ∈ Y := mem_section.mpr ⟨hw.1,Set.subset_union_left⟩
  have zm : z ∈ Y := mem_section.mpr ⟨hz.1,Set.subset_union_right⟩
  have eq : (Y : Set (Bits E)) = {0,w,z,z+w} := by
    refine Set.Subset.antisymm (fun _ h ↦ four hw hz h) ?_
    rintro _ (rfl|rfl|rfl|rfl)
    · exact Y.zero_mem
    · exact wm
    · exact zm
    exact Y.add_mem zm wm
  have ew := (erase_zero w w).mpr Set.Subset.rfl
  have ez := hz.2.1.2.1
  have nz : 0 ≠ z := fun e ↦ ez (by rw [← e,map_zero])
  have ns : 0 ≠ z+w := by
    intro e
    have k := congrArg (eraseWord w) e
    rw [map_zero,map_add,ew,add_zero] at k
    exact ez k.symm
  have diff : w ≠ z := fun e ↦ ez (by rw [← e,ew])
  have three : ({w,z,z+w} : Set (Bits E)).ncard = 3 := by
    refine Set.ncard_eq_three.mpr ⟨_,_,_,diff,?_,?_,rfl⟩
    · intro e
      exact nz (add_right_cancel ((zero_add w).trans e))
    intro e
    exact hw.2.1 (add_left_cancel ((add_zero z).trans e)).symm
  have count : (Y : Set (Bits E)).ncard = 4 := by
    rw [eq,Set.ncard_insert_of_notMem (by simp [hw.2.1.symm,nz,ns]),three]
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card] at count
  change Fintype.card ↥Y = 4 at count
  rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card] at count
  exact Nat.pow_right_injective (by decide : 1 < 2) (show 2 ^ finrank (ZMod 2) Y = 2^2 from count)

end WordPlane

theorem wordPlane : WordPlane := by
  intro E _ X w z hw hz
  refine ⟨WordPlane.rank hw hz,?_⟩
  intro x hx nx
  rcases (WordPlane.four hw hz hx).resolve_left nx with rfl|rfl|rfl
  · exact hw
  · apply WordPlane.elementary hw hz.1 hz.2.1
    obtain ⟨i,hi,zero⟩ := hz.2.2.2
    exact fun sub ↦ sub hi zero
  · apply WordPlane.elementary hw (X.add_mem hz.1 hw.1)
    · rw [map_add,(WordPlane.erase_zero w w).mpr Set.Subset.rfl,add_zero]
      exact hz.2.1
    obtain ⟨i,hi,one⟩ := hz.2.2.1
    have hit : w i = 1 := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ hi
    exact fun sub ↦ sub hi (by rw [Pi.add_apply,one,hit,CharTwo.add_self_eq_zero])

end GroupOptimization.GeneralDeltaIP.Clique
