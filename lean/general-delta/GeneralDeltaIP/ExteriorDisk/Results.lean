import GeneralDeltaIP.ExteriorDisk.Basic
import GeneralDeltaIP.ExteriorSample.Results

/-! # Tests with a bounded number of inputs suffice for a disk repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

theorem diskTables : DiskTables := diskTables_of_sample diskSample

theorem diskBound : DiskBound := by
  intro e
  obtain ⟨b,w,all⟩ := diskTables e
  refine ⟨repairCost (threshold b),w,?_⟩
  intro E _ n T inv free small
  obtain ⟨W,H,d,coord,alt⟩ := all T inv free small
  exact eitherRepair T W H (cyclic n) d b inv coord alt

end GroupOptimization.GeneralDeltaIP.Exterior
