import GeneralDeltaChallenges.Paper3GridExtraction
import GeneralDeltaIP.Paper3.SubwallResults
import GeneralDeltaIP.Paper3.WallProgramResult

/-! # Theorem 3.16, including the uniform extraction program -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

theorem gridAndWallExtraction : GridAndWallExtraction :=
  ⟨gridProjections,Subwall.Program.Input.extractionMachine⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
