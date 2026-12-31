import GeneralDeltaIP.GridBoth.Results
import GeneralDeltaIP.GridCorners.Results

/-! # The two crossing cuts of each essential exterior label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

variable {K E : Type} [Field K] [Fintype E] {U : Submodule K (E → K)}
    {T S X Y : Set E} {s w : ℕ}

theorem Critical.essential (h : Critical U T) {e : E} (he : e ∉ T) : Essential U T e := by
  have smaller : Nat.card ↥(survives e) < Nat.card E := by
    rw [Nat.card_coe_set_eq,← Set.ncard_univ]
    exact Set.ncard_lt_ncard ⟨Set.subset_univ _,fun sub ↦ sub (Set.mem_univ e) rfl⟩ (Set.toFinite _)
  have count := BothCuts.residual_count he
  exact ⟨fun g ↦ smaller.not_ge (h.least _ _ (.project .refl _) count g),
    fun g ↦ smaller.not_ge (h.least _ _ (.sectionSpace .refl _) count g)⟩

theorem crossing : Crossing := by
  intro K E _ _ U T s size h e he
  have essential := h.essential he
  obtain ⟨P,Q,R,H,left,right⟩ := bothCuts U T s e size h.linked he essential
  exact ⟨essential,P,Q,R,H,left,right,crossCorners U T s e P Q R H size h.linked he left right⟩

end GroupOptimization.GeneralDeltaIP.Grid
