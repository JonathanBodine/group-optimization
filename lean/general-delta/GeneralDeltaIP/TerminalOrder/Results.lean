import GeneralDeltaIP.TerminalColumns.Basic
import GeneralDeltaIP.Binary.Metric

/-! # Transfer of the boundary lower bound to a set of columns -/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Binary Module Relations
open scoped Classical

theorem orderTransfer : OrderTransfer := by
  intro K _ _ _ E M _ _ A f Q t m enc R _ g ker rigid X _ proper
  let col := fun e ↦ m (Pi.single e 1)
  let D := {e | col e ∉ X}
  have outside : (A ⊔ only D).map m ≤ whole (columns m \ X) Q := by
    rw [Submodule.map_sup, whole, ← lin_columns]
    refine sup_le_sup ?_ (Submodule.span_mono ?_)
    · rintro _ ⟨v, hv, rfl⟩
      exact (enc.mem v).mpr hv
    rintro _ ⟨e, he, rfl⟩
    exact ⟨⟨e, rfl⟩, he⟩
  have gap : A ⊔ only D ≠ ⊤ := by
    intro full
    apply proper
    refine le_antisymm (sup_le_sup_left (Submodule.span_mono Set.sdiff_subset) _) ?_
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨e, rfl⟩
    rw [full] at outside
    exact outside ⟨Pi.single e 1, Submodule.mem_top, rfl⟩
  have inside : (only Dᶜ).map m ≤ lin X := by
    rw [← lin_columns]
    apply Submodule.span_mono
    rintro _ ⟨e, he, rfl⟩
    exact not_not.mp he
  let U := (A ⊔ only D) ⊓ only Dᶜ
  have sub : U.map m ≤ boundary X (columns m \ X) Q :=
    le_inf ((Submodule.map_mono inf_le_right).trans inside)
      ((Submodule.map_mono inf_le_left).trans outside)
  have equal : finrank (ZMod 2) (U.map g) = finrank (ZMod 2) (U.map m) := by
    have hg := finrank_map_add_finrank_inf_ker U g
    rw [ker, ← enc.ker] at hg
    exact Nat.add_right_cancel (hg.trans (finrank_map_add_finrank_inf_ker U m).symm)
  exact (rigid D gap).trans (equal.trans_le (Submodule.finrank_mono sub))

end GroupOptimization.GeneralDeltaIP.Terminal
