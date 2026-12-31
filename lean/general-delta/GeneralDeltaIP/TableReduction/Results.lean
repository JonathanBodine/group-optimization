import GeneralDeltaIP.TableReduction.Estimate
import GeneralDeltaIP.Motions.Results
import GeneralDeltaIP.DeviceReduction.Results

/-! # The transfer-table reduction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain GroupConstrainedIP
open scoped Classical
open QuotientTable Localize

theorem tableReduction : TableReduction := by
  intro inputs q p hp
  obtain ⟨J, bound⟩ := inputs q p hp
  obtain ⟨m, hm, choose_motion⟩ := motions (q+1) J (by omega)
  refine ⟨m, hm, fun L ↦ ?_⟩
  obtain ⟨b, estimate⟩ := bound (roots.card * L)
  refine ⟨b + q * 2^q * (roots.card * L), ?_⟩
  intro G _ _ card cop I _ a P d shape test
  obtain ⟨F⟩ := build (P := P) fun i ↦ Classical.choice
    (choose_motion (card.trans (Nat.le_succ q)) (P.arm i) (P.quiet i))
  have dvd : Fintype.card (G ⧸ F.H) ∣ Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using F.H.card_quotient_dvd_card
  intro H _
  exact QuotientTable.estimate (d := d) (L := L) (b := b) (p := p) F card
    (fun {H} [Fintype H] ↦ estimate ((Nat.le_of_dvd Fintype.card_pos dvd).trans card)
      (cop.of_dvd_right dvd) (reduced F) d shape (rule F test))

theorem centered_of_tables (tables : TablePacking) : CenteredPacking :=
  centered_of_devices (tableReduction tables)

end GroupOptimization.GeneralDeltaIP.Packing
