import GeneralDeltaIP.CellMinor.Results
import GeneralDeltaIP.CellLocal.Results
import GeneralDeltaIP.CellGraph.Results
import GeneralDeltaIP.CellGraph.Graphic
import GeneralDeltaIP.CellOrder.Results
import GeneralDeltaChallenges.FlagInternal
import GeneralDeltaIP.Regularity.Closure

/-! # An internally four-connected minor of a small-cell kernel -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pair

open Finset Matrix Module Binary Function
open scoped Classical

theorem cellGraph : CellGraph := cellGraph_of_local localEdges

theorem cellBound : CellBound := by
  intro ι _ J d h hi
  have h₀ := regularDistance_le_finrank J
  have h₁ := regularDistance_le_corank J
  by_cases hι : 6 ≤ Fintype.card ι
  · by_cases ht : SmallCells J 3
    · obtain ⟨V,i,M,he,rfl⟩ := cellGraph J ht hi hι
      rw [(graphicKernel M he).zero]
      exact Nat.zero_le _
    obtain ⟨C,V,j,k,tag,A,f,rfl,hc,hd⟩ := h
    have hbad : ¬ (∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ 3) :=
      fun hh ↦ ht ⟨C,V,j,k,tag,A,f,rfl,hc,hh⟩
    obtain ⟨c,hc'⟩ := not_forall.mp hbad
    let X := tag ⁻¹' {c}
    have hsmall : Nat.card ↥(Xᶜ : Set ι) ≤ 3 := by
      by_contra! hh
      have := (hi.2 X).2 (by unfold X; omega) hh
      have ho : cutOrder (A ⊓ LinearMap.ker f) X ≤ 2 := hc.cutOrder_le c
      omega
    have he : Nat.card X + Nat.card ↥(Xᶜ : Set ι) = Fintype.card ι := by
      rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq,Set.ncard_add_ncard_compl]
      simp
    have : Nat.card X ≤ d := hd c
    omega
  omega

/-- The bound now holds simultaneously for all internally four-connected
minors, including the original space if it qualifies. -/
theorem SmallCells.internalTest {ι : Type} [Fintype ι]
    {J : Submodule (ZMod 2) (ι → ZMod 2)} {d : ℕ} (h : SmallCells J d) :
    Flag.InternalTest J (d + 3) :=
  fun Y hm hi ↦ cellBound Y d (cellMinor J Y d h hm) hi

end GroupOptimization.GeneralDeltaIP.Pair
