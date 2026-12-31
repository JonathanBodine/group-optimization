import GeneralDeltaChallenges.Supplied
import GeneralDeltaChallenges.Frame

/-! # Binary optimization on an encoded equation space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

/-- Auxiliary information for a particular equation space. For example,
the value can contain the signed displays of its summands. The machine
also receives an independent integral presentation of that space. -/
abbrev Encoding := (N : ℕ) → Submodule ℚ (Fin N → ℚ) → Value → Prop

def Represents (E : Encoding) (F : Family) : Prop :=
  ∀ N X z, E N X z → F N X

structure Base where
  n : ℕ
  h : ℕ
  T : Matrix (Fin h) (Fin n) ℤ
  f : Fin h → ℤ
  L : Labelling.{0} n
  extra : Value

namespace Base

variable (J : Base)

def input (I : Box J.n) (c : Fin J.n → ℤ) : Value :=
  .pair (.pair (.idx 1) (.rat 1))
    (.pair (.pair (.integerMatrix J.T) (.integerVector J.f))
      (.pair J.extra (.pair J.L.input (.pair I.input (.integerVector c)))))

structure Ready (E : Encoding) (D g : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ J.T).row
  cap : rho (rowSpace J.T) ≤ D
  order : J.L.m ≤ g
  display : E J.n (rowSpace J.T) J.extra

def feasible (I : Box J.n) (x : Fin J.n → ℤ) : Prop :=
  I.Contains x ∧ J.T *ᵥ x = J.f ∧ label J.L.γ x = J.L.r

def optimal (I : Box J.n) (c : Fin J.n → ℤ) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ x, J.feasible I x) ∨
  ∃ x, out = withResult (.integerVector x) ∧ J.feasible I x ∧
    ∀ y, J.feasible I y → c ⬝ᵥ x ≤ c ⬝ᵥ y

end Base

def BasePricingAt (E : Encoding) (D g : ℕ) : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ J : Base, J.Ready E D g →
    ∀ (I : Box J.n) (c : Fin J.n → ℤ),
    let x := J.input I c
    Runs q d e (cost x) x (J.optimal I c)

def BasePricing (E : Encoding) (D : ℕ) : Prop := ∀ g : ℕ, BasePricingAt E D g

structure Displayed (E : Encoding) (D g : ℕ) (J : Task) : Prop where
  full : LinearIndependent ℚ (overQ J.T).row
  cap : rho (rowSpace J.T) ≤ D
  order : J.L.m ≤ g
  display : E J.n (rowSpace J.T) J.extra

/-- Pricing the encoded space with arbitrary group bounds permits
residue constraints of any fixed rank and bounded period. -/
def DisplayFactor : Prop :=
  ∀ (E : Encoding) (D : ℕ), BasePricing E D →
    ∀ {Ω : Type} (J : Ω → Task) (R U g : ℕ),
      (∀ i, (J i).r ≤ R ∧ 0 < (J i).S ∧ (J i).S ≤ U ∧ Displayed E D g (J i)) →
        FactorCode J

structure SplitData (E : Encoding) (D R M g B d : ℕ) (J : Task)
    : Prop extends Displayed E D g J where
  rank : J.r ≤ R
  entry : ∀ i j, |J.W i j| ≤ (M : ℤ)
  target : ∀ i, |J.t i| ≤ ((J.n * M : ℕ) : ℤ)
  split : Splits J.T J.W B
  lattice : FullGains J.T J.W d

def DisplayExact : Prop :=
  ∀ (E : Encoding) (D : ℕ), BasePricing E D →
    ∀ R M g B d : ℕ, 0 < B → 0 < d → UniformExact (SplitData E D R M g B d)

end GroupOptimization.GeneralDeltaIP.Gain
