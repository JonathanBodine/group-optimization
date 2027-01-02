import TrimodularChallenges.UnitProgram
import TrimodularIP.Program

/-!
# Interface between the trial threshold test and recovery

For each fixed upper bound one program handles all trials up to that
bound. Only the current trial is in the input. The procedure receives
the two machine units from the enclosing algorithm.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open IP GroupSFM.Machine Polyhedra

def TimedTests : Prop :=
  ∀ bound : ℕ, ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ}
    (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ), 2 ≤ T → T ≤ bound →
    (overQ X.Q).rank = n → RankMinors X.Q 3 →
    GroupConstrainedIP.Runs q d e (m + n + (X.encoded w).width + (Value.rat t).width)
      (.pair (Seed.seed true) (.pair (X.encoded w) (.pair (.rat t) (.idx T))))
      (fun out ↦ ∃ b, out = .bit b ∧ X.TrialAnswer w t T b)

end GroupOptimization.TrimodularIP.UnitBox
