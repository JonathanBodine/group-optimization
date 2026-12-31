import GeneralDeltaIP.DeckCode.Results
import GeneralDeltaIP.BidCode.Results
import GeneralDeltaIP.Bid.Results
import GeneralDeltaIP.PinnedTable.Results
import GeneralDeltaIP.Finds.Results

/-! # Compute one ordinary candidate and one adjusted profit function -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

theorem dealCode (K r : ℕ) : DealCode K r := by
  intro Ω src n G A w P Y U arg pins y u pack inside size
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have target := Binary.map seed (y.pair pins) fun _ t ↦ interCode (A := Y) (B := P) t.fst t.snd
  obtain ⟨T,ok,out⟩ := pinnedCode r arg pins target pack inside (fun _ ↦ inter_subset_right)
  obtain ⟨S,covers,data⟩ := Bid.tableCode K r arg pins pack inside size
  have score := Binary.map seed (y.pair u) fun _ t ↦ Bid.coeffCode (Y := Y) (U := U) t.fst t.snd
  obtain ⟨Z,bound,profit⟩ := Bid.bidCode Bid.priceProgram Bid.priceBound
    (w := w) seed arg.snd.snd.snd pins score data (fun i ↦ by positivity)
  refine ⟨fun i ↦ ⟨T i, Bid.adjust (w i) (Z i)⟩, ?_, out.pair profit⟩
  exact fun i ↦ makeDeal (ok i).1 (ok i).2 (covers i) (bound i)

end GroupOptimization.GeneralDeltaIP.Stable
