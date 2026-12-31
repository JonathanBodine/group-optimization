import GeneralDeltaIP.RailOrientSecond.Results
import GeneralDeltaIP.RailStrand.Results
import GeneralDeltaIP.RailStrandPair.Results
import GeneralDeltaIP.RailGridFinish.Results
import GeneralDeltaIP.RailsCenter.Results
import GeneralDeltaIP.RecordsSelect.Results
import GeneralDeltaIP.SquareTestConflict.Results
import GeneralDeltaIP.RailReadCrop.Results
import GeneralDeltaIP.RailRead.Results
import GeneralDeltaChallenges.RailReadCombined

/-! # From the two ordered lists to the flag bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailRead

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block SquareTest Records Rails RailPlan RailOrder RailGrid Readout

variable {I J K X Y E M F R C S T W V : Type}
    {d h k m n p r s t l b : ℕ}

theorem boundOf (split : Separate) (join : Combine) (inj : PoolInj) : Bound := by
  intro J _ p n k P pos q low
  obtain ⟨l,a,u,e,place,solve,order⟩ := primaryResult q pos
  let dir := forward q.first.col a
  obtain ⟨r,rev,b,s,sorted,direction,place',solve',order'⟩ := secondaryResult q pos (!dir)
  let v := q.first.col
  let w := sampleCol q rev
  have cross : independent v w := by
    intro i j i' j'
    exact q.separate i (transform rev j) i' (transform rev j')
  have first := lay v u a e dir q.firstOrdered q.first.margin place rfl order
  have second := lay w s b (orient (!dir)) (!dir) sorted
    (fun i ↦ q.margin (transform rev i)) place' direction order'
  have layout := matchStrands pos q.firstOrdered sorted cross first second
  have net : network (outlets v w u s e (!dir)) (tiesAt v w u s) :=
    networkResult layout.1 layout.2
  obtain ⟨Q,aligned,edit⟩ := Rails.center q rev (by omega)
  have small := crop (k := k+6) Q (pool q rev) (inj q rev) (editGrid P Q low edit)
  obtain ⟨unit,enc,code⟩ := join (split q rev aligned) solve solve' e (!dir)
  exact RailRead.count net code small

theorem conflictOf (bounded : Bound) : SquareTest.Conflict := by
  intro k
  obtain ⟨b,h,large,test⟩ := selectRecords ((k+7)*3+1) ((k+7)*4) (by omega)
  refine ⟨b,h,large,?_⟩
  intro J _ n P low bad
  by_contra far
  obtain ⟨q⟩ := test P bad far
  have := bounded (p := k+7) (by omega) q low
  omega

end GroupOptimization.GeneralDeltaIP.RailRead
