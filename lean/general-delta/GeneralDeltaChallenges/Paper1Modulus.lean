import GeneralDeltaChallenges.Paper1Radix

/-! # A uniform program for the least-modulus assertion of Theorem 1.5

These are local calls. The bounds K,R allow a polynomial range of
image coordinates and a constant number of rows. The constants D and
B here bound the cap of the comparison and its gain splitting lengths,
respectively. None of these parameters or the period is input data. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1.Slice

open GroupSFM.Machine GroupConstrainedIP Matrix

def radius (K n : ℕ) := K * (n+1) * (n+1)

def ranged (I : Slice) (K : ℕ) : Prop :=
  (∀ y, I.X y → ∀ j, |(I.J.W *ᵥ y) j| ≤ (radius K I.J.n : ℤ)) ∧
    ∀ j, |I.J.t j| ≤ (radius K I.J.n : ℤ)

structure Admissible (I : Slice) (D g K R B : ℕ) : Prop where
  rank : I.J.r ≤ R
  group : I.J.L.m ≤ g
  full : LinearIndependent ℚ (overQ I.J.T).row
  cap : Cap.AtMost (Cap.rowSpace I.J.T) D
  range : I.ranged K
  nonneg : 0 ≤ I.u
  digits : ∃ c, I.radix c
  split : Gain.Splits I.J.T I.J.W B

def ceiling (R g B : ℕ) := (Finset.range (R+1)).sup (fun r ↦ S7.period r g B) + 1

def LeastModulus : Prop :=
  ∀ D g K R B : ℕ, 0 < D → 0 < g → 0 < B →
    ∃ (q : ICode) (d e : ℕ), ∀ I : Slice, I.Admissible D g K R B →
      Runs q d e (Gain.cost I.input) I.input (I.correct (ceiling R g B))

end GroupOptimization.GeneralDeltaIP.Paper.S1.Slice
