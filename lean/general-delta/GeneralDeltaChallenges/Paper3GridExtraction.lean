import GeneralDeltaChallenges.Paper3WallProgramResult

/-! # Theorem 3.16, binary grid minors and exact rational wall projections -/

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

/-- The first conjunct includes the binary and rational existence statements
and the bound on search calls. The second gives the uniform integer machine
for part (3), with the original subdivision as an explicit path list. -/
def GridAndWallExtraction : Prop := GridProjections ∧ Subwall.Program.Input.ExtractionMachine

end GroupOptimization.GeneralDeltaIP.Paper.S3
