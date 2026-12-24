module

public import TrimodularChallenges.Main
public import TrimodularChallenges.Threshold

/-!
# Unit-box subroutine of Proposition 2.3 and Theorem 3.6

Count input width in the time parameter for this subroutine alone.
Fixed positions are an explicit bit mask. Empty arrays are allowed.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox

open IP GroupConstrainedIP GroupSFM.Machine Polyhedra
open scoped Classical

variable {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n)

/-- Dense row arrays, fixed-position mask, then objective. -/
def encoded : Value :=
  .pair (.integerMatrix X.Q) (.pair (.integerVector X.a)
    (.pair (.vec m fun i ↦ .bit (decide (i ∈ X.fixed))) (.integerVector w)))

def reply (out : Value) : Prop :=
  (out = noResult ∧ X.Optimum w none) ∨
  ∃ x, out = withResult (.integerVector x) ∧ X.Optimum w (some x)

/-- The dimension sum and the largest input register width bound the
binary length polynomially. These bounds are required on every valid
instance. The algorithm receives neither a trial bound nor its proof. -/
def BinarySolver : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {m n : ℕ} (X : UnitBox (Fin m) n) (w : Vec ℤ n),
    (overQ X.Q).rank = n → RankMinors X.Q 3 →
      GroupConstrainedIP.Runs q d e (m + n + (X.encoded w).width)
        (X.encoded w) (X.reply w)

end GroupOptimization.TrimodularIP.UnitBox
