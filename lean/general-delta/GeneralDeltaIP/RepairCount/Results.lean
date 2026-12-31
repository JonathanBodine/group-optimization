import GeneralDeltaChallenges.RepairCount
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # Clearing the nonexceptional pins and counting binary patterns -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Function
open scoped Classical

/-- Each active pin has a unit release that can be matched on the output
coordinates outside the three charts. Subtract it before clearing the rest. -/
theorem clearPins : ClearPins := by
  intro I _ W D O B free x hx zero
  induction count : (D ∩ support x).ncard using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases done : zeroOn D x
    · exact ⟨x, mem_cut.mpr ⟨hx, done⟩, fun _ _ ↦ rfl⟩
    unfold zeroOn at done
    push Not at done
    obtain ⟨d, hd, nz⟩ := done
    obtain ⟨z, hz, unit⟩ := (onUnits W D).mp free d hd
    have good : d ∉ excSet W D O B := fun bad ↦ nz (zero d bad)
    have matchZ : agrees (center W D) (O \ ⋃ i, B i) z :=
      by_contra fun bad ↦ good ⟨hd, z, ⟨hz, unit⟩, bad⟩
    have next : zeroOn (excSet W D O B) (x - z) := by
      intro i hi
      have ne : i ≠ d := fun eq ↦ good (eq ▸ hi)
      exact sub_eq_zero.mpr ((zero i hi).trans ((unit i hi.1).trans (ite_eq_right ne)).symm)
    have strict : D ∩ support (x - z) ⊂ D ∩ support x := by
      have one := (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ nz
      have off : d ∉ support (x - z) := fun hit ↦ hit (sub_eq_zero.mpr (by simp [one, unit d hd]))
      refine ⟨?_, fun sub ↦ off (sub ⟨hd, nz⟩).2⟩
      rintro i ⟨hi, hit⟩
      have ne : i ≠ d := fun eq ↦ off (eq ▸ hit)
      exact ⟨hi, fun miss ↦ hit (sub_eq_zero.mpr (miss.trans ((unit i hi).trans
        (ite_eq_right ne)).symm))⟩
    obtain ⟨y, hy, agree⟩ := ih _ ((Set.ncard_lt_ncard strict).trans_eq count)
      (x - z) (W.sub_mem hx hz) next rfl
    obtain ⟨t, ht, same⟩ := matchZ
    refine ⟨y + t, (center W D).add_mem hy ht, fun i hi ↦ ?_⟩
    change x i = y i + t i
    rw [← same i hi, ← agree i hi]
    exact (sub_add_cancel _ _).symm

theorem countPatterns : CountPatterns := by
  intro I J _ _ A L x unique
  let f : L → A → ZMod 2 := fun i a ↦ x i a
  have inj : Injective f := by
    intro i j eq
    exact Subtype.ext (unique i i.property j j.property (fun a ha ↦ congrFun eq ⟨a, ha⟩))
  have bound := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fun, ZMod.card] at bound
  simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using bound

end GroupOptimization.GeneralDeltaIP.PairRepair
