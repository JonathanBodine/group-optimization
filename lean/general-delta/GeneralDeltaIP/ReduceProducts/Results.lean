import GeneralDeltaIP.Neighborhood.Results
import GeneralDeltaIP.ReadFrame.Results
import GeneralDeltaIP.ReadProducts.Results
import GeneralDeltaIP.PriceProducts.Results
import GeneralDeltaIP.TerminalProduct.Results

/-! # From individual signed factors and gain splitting to the IP theorem -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

theorem reduceProducts : ReduceProducts := by
  intro split price
  apply route
  intro D hd a
  let t := level D a
  let q := qBound t
  let E := products (reported q) t
  let C := max D (2^(2^t*q))
  have enough : D ≤ C := le_max_left _ _
  have base : priced E := fun b hb g ↦
    priceProducts _ t b g hb (price q b hb g)
  have near := neighborhood E (readProducts _ t (readFrame q)) (split q t) base D C
    (total t t) D (by omega) enough
  apply Gain.Cut.weaken (F := around E C (total t t)) (C := D) _ near
  rintro n X z cap ⟨R,ok,dist,small,_⟩
  exact ⟨cap,R,ok,small.trans (le_max_right _ _),(distance_le_codimSum _ _).trans dist⟩

end GroupOptimization.GeneralDeltaIP.Terminals
