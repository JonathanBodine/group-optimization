import GeneralDeltaIP.MarkStop.Lift

/-! # A minimal labelled minor admits no proper movable replacement -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

open Stopping Thinning

theorem stop : Stop := by
  intro ι C _ _ B e X Q H h q pins bare move ord
  let D := Q ∪ Xᶜ
  have onD (c j) : e c j ∈ D := or_iff_not_imp_right.mpr fun y ↦
    by_contra fun z ↦ bare c j ⟨by_contra y,z⟩
  let r : C → Fin 3 → ↥D := fun c j ↦ ⟨e c j,onD c j⟩
  let W := project (center B H) D
  have minor : Tagged B e W r := by
    refine ⟨Subtype.val,H,Subtype.val_injective,?_,fun _ _ ↦ rfl,rfl⟩
    intro i hi
    exact i.property.elim (pins hi).2 (fun a ↦ a (pins hi).1)
  have sep : Separated r univ := fun c hc d hd ne i j eq ↦
    h.separate c hc d hd ne i j (congrArg Subtype.val eq)
  have sums (c) (_ : c ∈ univ) : SumLaw W (r c) := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.sums c x hx.1
  have good : Links W r univ 0 := by
    intro S
    obtain ⟨T,clean,same,le⟩ := Mark.round W r univ S sep sums
    have ha := partition r univ S
    have hb := partition r univ T
    rw [same] at hb
    have opp : (side r univ Sᶜ).card = (side r univ Tᶜ).card := by omega
    rw [Nat.add_zero,opp,← same]
    apply le_trans _ le
    have tag : ∀ c j, (r c j).val = e c j := fun _ _ ↦ rfl
    rcases Stopping.select tag move T clean with a|b
    · exact Fits.bound h.toFrame tag q pins ord a
    have b' := Fits.bound h.toFrame tag q pins ord b
    rw [compl_compl,cutOrder_compl,min_comm] at b'
    exact b'
  have size := h.least W r minor good
  intro i hi
  by_contra hn
  have absent : i ∉ D := fun x ↦ x.elim hn (fun n ↦ n hi)
  exact (not_lt_of_ge size) (Fintype.card_subtype_lt absent)

end GroupOptimization.GeneralDeltaIP.Mark
