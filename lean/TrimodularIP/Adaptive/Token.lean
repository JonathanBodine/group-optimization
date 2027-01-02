import TrimodularIP.SearchCode.Compose
import TrimodularIP.SearchCode.TimedTests

/-! # Uniform trial input for the adaptive algorithm

The second index is the exact size of the enumeration tree at this
trial. The algorithm starts at trial two and squares this index on
doubling. It is work space computed by the algorithm.
-/

noncomputable section
namespace GroupOptimization.TrimodularIP.UnitBox

open IP GroupSFM.Machine Polyhedra Margin

def quota (m T : ℕ) := (m+1)^(2340*T)

def token (m T : ℕ) := Value.pair (.idx T) (.idx (quota m T))

def paddedTestInput {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ) :=
  Value.pair (Seed.seed true) (.pair (X.encoded w) (.pair (.rat t) (token m T)))

/-- The same code works at every trial, with a polynomial cost in the
padded size. The full algorithm charges the padding only on reached trials. -/
def PaddedTests : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ}
    (X : UnitBox (Fin m) n) (w : Vec ℤ n) (t : ℤ) (T : ℕ), 2 ≤ T →
    (overQ X.Q).rank = n → RankMinors X.Q 3 →
    GroupConstrainedIP.Runs q d e (size (paddedTestInput X w t T))
      (paddedTestInput X w t T) (fun out ↦ ∃ b, out = .bit b ∧ X.TrialAnswer w t T b)

end GroupOptimization.TrimodularIP.UnitBox
