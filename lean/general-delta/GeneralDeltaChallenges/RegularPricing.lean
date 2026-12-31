import GeneralDeltaChallenges.FactorTable
import GeneralDeltaChallenges.SingleGain

/-! # Uniform pricing of exact gain equations

The programs here work for *every* tabulation of every finite abelian
group within the order bound. They compute the requisite modulus
internally. The modulus field of the external request may be zero.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix GroupSFM.Machine GroupConstrainedIP

/-- One program is required for the entire class of tasks. -/
def UniformExact (P : Task → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Task, P J → ∀ (I : Box J.n) (c : Fin J.n → ℤ),
    let x := J.query I c
    Runs q d e (cost x) x (J.optimal I c)

def UniformFactor (P : Task → Prop) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Task, P J → ∀ (I : Box J.n) (c : Fin J.n → ℤ),
    let x := J.query I c
    Runs q d e (cost x) x (J.relaxed I c)

def UniformTransfer : Prop :=
  ∀ (P : Task → Prop) (R M : ℕ), (∀ J, P J → J.Good R M) →
    UniformFactor P → UniformExact P

/-- A solved pricing class with no factor oracle. The equation basis
may be any independent integral presentation of a cap-one space. -/
structure RegularData (R M g B d : ℕ) (J : Task) : Prop where
  rank : J.r ≤ R
  entry : ∀ i j, |J.W i j| ≤ (M : ℤ)
  target : ∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)
  order : J.L.m ≤ g
  full : LinearIndependent ℚ (overQ J.T).row
  regular : Cap.AtMost (Cap.rowSpace J.T) 1
  split : Splits J.T J.W B
  lattice : FullGains J.T J.W d

def RegularPricing : Prop :=
  ∀ R M g B d : ℕ, 0 < B → 0 < d → UniformExact (RegularData R M g B d)

/-- One extra row over a TU factor. The nonzero pivot condition
says the extra row is independent modulo the equation rows. -/
structure SingleData (M g d : ℕ) (J : Task) : Prop where
  rank : J.r = 1
  entry : ∀ i j, |J.W i j| ≤ (M : ℤ)
  target : ∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)
  order : J.L.m ≤ g
  full : LinearIndependent ℚ (overQ J.T).row
  tu : J.T.IsTotallyUnimodular
  pivot : ∃ K, ((fromRows J.T J.W).submatrix id K).det ≠ 0
  bound : ∀ K, ((fromRows J.T J.W).submatrix id K).det.natAbs ≤ d

def SinglePricing : Prop :=
  ∀ M g d : ℕ, 0 < d → UniformExact (SingleData M g d)

end GroupOptimization.GeneralDeltaIP.Gain
