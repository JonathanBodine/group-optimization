import GeneralDeltaIP.ActualRepair.Results
import GeneralDeltaIP.ActualConvert.Results
import GeneralDeltaIP.ActualRestrict.Results
import GeneralDeltaIP.ForestComplete.Results

/-! # A grounded lift on actual vertices preserving all specified relations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Actual

open Finset Matrix Module Binary Function Cap Saturation
open Gain.Reading
open scoped Classical

open StarRepair Subdivision

theorem lift : Lift := by
  intro N m D k d a z L R cap close relation
  obtain ⟨S,M,small,mark,dist⟩ := ForestLift.comparison a z L cap close
  obtain ⟨A,simple,hit,space,err⟩ := Actual.convert a z S M mark
  rw [← space] at dist
  have cmp := (distance_triangle (modTwo L) (tension (ZMod 2) a z)
    (readings (ZMod 2) A)).trans (Nat.add_le_add close ((distance_comm _ _).trans_le
      (err.trans small)))
  have defect : Defect A (defectBound D k) := compareRanks L A cap dist cmp
  have sparse (r) (hr : r ∈ R) : r ∈ dual L ∧ thin A r d :=
    ⟨(relation r hr).1,le_trans ((Actual.restrict (p := 0) a z S A hit).1 r) (relation r hr).2⟩
  obtain ⟨p,s,inj,ok⟩ := repair A L R simple dist defect sparse
  exact ⟨p,s,A.submatrix id s,inj,(Actual.restrict a z S A hit).2 s ok.simple ok.root,ok⟩

end GroupOptimization.GeneralDeltaIP.Actual
