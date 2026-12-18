module

public import Mathlib
public import Challenges.Model
public import Challenges.GroupConstrainedIP.IntervalOptimization

/-!
# The signed minor sets and the two rank-order promises
-/

@[expose] public section

noncomputable section

namespace GroupOptimization

namespace GroupConstrainedIP

open GroupSFM GroupSFM.Machine IP Matrix

variable {p n : ℕ}

/-- Membership in the signed set S(a) of Theorem 15.5. -/
def InMinorSet (a x : ℤ) : Prop :=
  x = 0 ∨ |x| = 1 ∨ |x| = |a| ∨ |x| = |a + 1| ∨ |x| = |2 * a + 1|

/-- The numerical promises in Theorems 15.5 and 15.6 and Corollary 15.7 exclude
four values of a. The polynomial evaluation in Theorem 15.5 allows every integer. -/
def PermittedParameter (a : ℤ) : Prop := a ∉ ({-3, -2, 1, 2} : Set ℤ)

/-- The rank-order restriction in Theorem 15.6 and Corollary 15.7.
The same a works for every minor. Repeated indices add zeros. At rank zero the minor is 1. -/
def RankOrderPromise (A : Matrix (Fin p) (Fin n) ℤ) : Prop :=
  let s := (overQ A).rank
  ∃ a : ℤ, PermittedParameter a ∧
    ∀ (I : Fin s → Fin p) (J : Fin s → Fin n), InMinorSet a (A.submatrix I J).det

/-- The gcd condition of Theorem 15.6, over the absolute rank-order minors. -/
def Primitive (A : Matrix (Fin p) (Fin n) ℤ) : Prop :=
  let s := (overQ A).rank
  Finset.univ.gcd (fun IJ : (Fin s → Fin p) × (Fin s → Fin n) ↦
    (A.submatrix IJ.1 IJ.2).det.natAbs) = 1

end GroupConstrainedIP

end GroupOptimization
