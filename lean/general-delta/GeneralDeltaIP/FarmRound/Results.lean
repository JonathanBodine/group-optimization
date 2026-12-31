import GeneralDeltaIP.FarmRound.MarkCode
import GeneralDeltaIP.BonusScheme.Results
import GeneralDeltaIP.SiteOracle.Results

/-! # Compiled rounding on signed placements with the prescribed gain -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Finset
open scoped Classical

open GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Cube Stable GroupSFM GroupSFM.Machine TrimodularIP.Margin

theorem farmRound : FarmRound := by
  obtain ⟨select,sel,code⟩ := plainSiteOracle
  refine ⟨select,sel,?_⟩
  intro Ω src q g n s p F L γ y seed data lab labels ok pack size v
  have arg := schemeCode (F := F) (y := y) code seed data ok v
  have test := tests (F := F) (y := y) (γ := γ) (L := L) code seed data ok v lab labels
  have spec (i : Ω) := layerBonus _ _ (pack i) (weights_nonneg (ok i) sel (y i))
  have card (i : Ω) : Fintype.card (L i).G ≤ g := by
    rw [Fintype.card_congr (L i).e.symm,Fintype.card_fin]
    exact size i
  obtain ⟨r,ans,res⟩ := Bonus.pricing (g := g) (d := 3) (r := q) seed arg test
    (fun i ↦ checkable (card i)) (fun i ↦ (spec i).1) (fun i ↦ (spec i).2.1)
  refine ⟨fun i ↦ decode (F i) select (y i) (r i), ?_,
    fun i ↦ decode_answer (ok i) sel (pack i) (ans i)⟩
  have got := bitData_iff.mp res
  obtain ⟨x,b⟩ := wordCode (F := F) (y := y) code seed data ok v (maskCode got.snd)
  have flag := Binary.map (bitData_iff.mp seed) (got.fst.pair (bitData_iff.mp b))
    (z := fun i ↦ .bit (decide (decode (F i) select (y i) (r i)).yes))
    fun _ h ↦ (h.fst.conj h.snd).iff fun _ ↦ Iff.rfl
  exact bitData_iff.mpr (flag.pair (bitData_iff.mp x))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
