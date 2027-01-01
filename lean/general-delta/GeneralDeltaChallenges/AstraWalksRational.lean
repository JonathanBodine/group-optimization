import GeneralDeltaChallenges.FlowEqualitySkew
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.MvPowerSeries.Derivative
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! # Appendix I. The regular ring at a coordinate subspace

The complement field sits inside the original fraction field. Specialization
is the constant coefficient of the expansion with values in this field.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
open MvPolynomial Finset
open scoped Classical

variable {I K : Type} [Field K] {M : Set I}

abbrev Poly (I K : Type) [Field K] := MvPolynomial I K
abbrev Rat (I K : Type) [Field K] := FractionRing (Poly I K)
abbrev liftP := algebraMap (Poly I K) (Rat I K)
abbrev Diff (I K : Type) [Field K] := I → Derivation K (Rat I K) (Rat I K)

def Partial (d : Diff I K) := ∀ i p, d i (liftP p) = liftP (pderiv i p)

def other (K : Type) [Field K] (M : Set I) : IntermediateField K (Rat I K) :=
  IntermediateField.adjoin K {z | ∃ i ∉ M, z = liftP (X i)}

def splitVar (K : Type) [Field K] (M : Set I) (i : I) : Poly M (other K M) :=
  if h : i ∈ M then X ⟨i,h⟩ else
    C ⟨liftP (X i),IntermediateField.subset_adjoin K _ ⟨i,h,rfl⟩⟩

def separate (K : Type) [Field K] (M : Set I) : Poly I K →ₐ[K] Poly M (other K M) :=
  aeval (splitVar K M)

abbrev Series (K : Type) [Field K] (M : Set I) := MvPowerSeries M (other K M)

def regular (M : Set I) (f : Rat I K) :=
  ∃ p q : Poly I K, constantCoeff (separate K M q) ≠ 0 ∧ f * liftP q = liftP p

def NoTerm (F : Series K M) (i : M) :=
  ∀ n : M →₀ ℕ, n i ≠ 0 → MvPowerSeries.coeff n F = 0

structure Expansion (M : Set I) (d : Diff I K) where
  domain : Subring (Rat I K)
  atZero : ∀ f, f ∈ domain ↔ regular M f
  poly : ∀ p : Poly I K, liftP p ∈ domain
  series : domain →+* Series K M
  onPoly : ∀ p, series ⟨_,poly p⟩ = (separate K M p : Series K M)
  injective : Function.Injective series
  independent : ∀ f : Rat I K, (∀ i ∈ M, d i f = 0) ↔ f ∈ other K M
  specialize : ∀ f : Rat I K, (∀ i ∈ M, d i f = 0) →
    ∃ h : f ∈ domain, ((MvPowerSeries.constantCoeff (series ⟨f,h⟩) : other K M) : Rat I K) = f
  derivative : ∀ f : domain, ∀ i : M, ∃ h : d i f ∈ domain,
    series ⟨_,h⟩ = MvPowerSeries.pderiv i (series f)
  absent : ∀ f : domain, ∀ i : M, NoTerm (series f) i → d i f = 0

def RationalFunctions : Prop :=
  ∀ {I K : Type} [Field K] [CharZero K],
    (∃ d : Diff I K, Partial d) ∧
    ∀ d : Diff I K, Partial d →
      (∀ M : Set I, Nonempty (Expansion M d)) ∧
      ∀ f, (∀ i, d i f = 0) → ∃ c : K, algebraMap K (Rat I K) c = f

end GroupOptimization.GeneralDeltaIP.AstraWalks.Rational
