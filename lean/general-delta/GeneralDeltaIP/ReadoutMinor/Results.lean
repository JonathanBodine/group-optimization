import GeneralDeltaIP.ReadoutMinor.Basic
import GeneralDeltaIP.ReadoutCopy.Results
import GeneralDeltaIP.ReadoutMiddle.Results
import GeneralDeltaIP.ReadoutOuter.Results
import GeneralDeltaIP.ReadoutCycle.Results
import GeneralDeltaIP.ReadoutDiagonal.Basic
import GeneralDeltaIP.ReadoutGrades.Results

/-! # Nonregularity of repeated cycle and ladder tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Readout

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

theorem inheritFlags : Inherit := inheritOf copyFlags

theorem cycleBad : CycleBad :=
  fun h ↦ sevenBad (inheritFlags _ _ cycleExtract 0 h)

theorem ladderBad : LadderBad := by
  intro p h
  have test : extracts (ladder p) seven := by
    by_cases center : p 1 = 2
    · exact middle p center
    · exact outer p center
  exact sevenBad (inheritFlags _ _ test 0 h)

theorem manyCycles : ManyCycles := manyCyclesOf diagonal cycleBad

theorem manyLadders : ManyLadders := manyLaddersOf diagonal ladderBad

end GroupOptimization.GeneralDeltaIP.Readout
