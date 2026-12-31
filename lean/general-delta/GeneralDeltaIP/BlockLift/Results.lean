import GeneralDeltaIP.BlockLift.Determine

/-! # Lifting gains on both shores before merging blocks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Block

open Finset Matrix Module Binary Function
open scoped Classical

variable {ι C : Type} [Fintype ι] {U : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {D I R X : Set ι} {A : Set R}

variable [Fintype C]

theorem Pivots.rank_section (hp : Pivots U p I) (hx : Whole p X) :
    finrank (ZMod 2) (sectionSpace (center U I) X) + Nat.card ↥(X ∩ I) =
      finrank (ZMod 2) (sectionSpace U X) := by
  obtain ⟨h₁,h₂⟩ := clear_eq U p I X hp hx
  have := cutOrder_add_finrank_sectionSpace U X
  have := cutOrder_add_finrank_sectionSpace (center U I) X
  omega

theorem lift_eq : Lift := by
  intro ι C _ _ B p I R A hp hr ha K hl hm
  obtain ⟨X,hx,hd,he⟩ := ha.whole
  refine ⟨X,hx,?_,?_,?_,hd,he⟩
  · rw [← (clear_eq _ _ _ _ hp hx).2,cutOrder,cutOrder,← hr.rank]
    exact Nat.sub_le_sub_right (Nat.add_le_add hd.rank he.rank) _
  all_goals
    have h₁ := cutOrder_add_finrank K A
    have h₂ := finrank_sectionSpace_add_finrank_project (center B I) X
    have h₂' := finrank_sectionSpace_add_finrank_project (center B I) Xᶜ
    rw [compl_compl] at h₂'
    have h₃ : finrank (ZMod 2) K = finrank (ZMod 2) (center B I) := hr.rank
    have h₄ := hp.rank_section hx
    have h₄' := hp.rank_section hx.compl
    have h₅ := he.rank
    have h₅' := hd.rank
    unfold PrivateGain
    dsimp only [K] at *
    omega

end GroupOptimization.GeneralDeltaIP.Block
