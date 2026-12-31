import GeneralDeltaChallenges.BlockRestoration
import GeneralDeltaIP.BlockDetach.Results
import GeneralDeltaIP.BlockGood.Results
import GeneralDeltaIP.BlockOne.Results
import GeneralDeltaIP.FlagInternal.Results

/-! # Order-one restoration with no assumption on the number of blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

theorem quantitative : Quantitative := by
  intro ι C _ _ U p I ds hp
  let T := univ.filter fun c ↦ Bad U (fiber p c)
  obtain ⟨H,L,V,_,_,_,hv,hv'⟩ := detach U p T
    (fun c hc ↦ ⟨(mem_filter.mp hc).2,(ds c).2⟩)
  have hgood : ∀ c ∈ Tᶜ, Good U (fiber p c) := by
    intro c hc
    exact ⟨(ds c).1,(ds c).2.1,fun he ↦ (mem_compl.mp hc)
      (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
  have hδ := goodDistance U p I Tᶜ hp hgood
  have h : region p Tᶜ = (region p T)ᶜ := by ext i; simp [region]
  rw [h] at hδ
  exact (regularDistance_triangle U V).trans (Nat.add_le_add hv (hv'.trans hδ))

theorem restoreBlocks : RestoreBlocks := by
  intro k a
  refine ⟨2 * 2 ^ (k + 1) + 4 * a,?_⟩
  intro ι C _ _ U p I count ds hp hcenter
  exact (quantitative U p I ds hp).trans (Nat.add_le_add
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ count)))
    (Nat.mul_le_mul_left 4 hcenter))


theorem restoreOne : Flag.RestoreOne := orderOneReduction restoreBlocks

theorem internalReduction : InternalReduction := Flag.restoration restoreOne

end GroupOptimization.GeneralDeltaIP.Block
