import GeneralDeltaChallenges.DeviceLimits
import GeneralDeltaChallenges.DeviceCliqueLimit

/-!
# Proposition 3.7(3) and Corollary 3.10

The aggregate relation R is a direct sum over the device labels. Its
input projection is full and each block uses at most two input bits.
An ordinary coordinate uses the identity device with one bit. The
catalogue consists of exactly the nonzero functionals exposed by pins.
Retaining t makes statements about the original device shores possible.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Device DeviceClique GroupOptimization.GeneralDeltaIP.Flag

variable {E M C : Type}

def CompressionOn (t : E → C) (U : Space E) (V : Space M) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (u : I → C) (R : Relations.Rel E I) (s : M → C)
    (g : M → Form I), Inputs t u R ∧ Catalog t R s g ∧
    V ≤ LinearMap.range (LinearMap.pi g) ∧ U = feed R (V.comap (LinearMap.pi g))

/-- The quantitative bound refers to the original device projections. -/
def CompressionBound : Prop :=
  ∀ k a d : ℕ, ∃ b : ℕ, ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (U : Space E) (V : Space M), CompressionOn t U V →
    nonregularity V ≤ nonregularity U ∧
    (nonregularity U ≤ k → regularDistance V ≤ a →
      (∀ c, regularDistance (project U (t ⁻¹' {c})) ≤ d) → regularDistance U ≤ b)

/-- A step with edit budget h and lower bound n on the width outside
each device. Singleton blocks need no such test, allowing identity steps. -/
def WideStep [Fintype E] (U : Space E) (V : Space M) (h n : ℕ) : Prop :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C) (W Z : Space E),
    Polarity U W ∧ distance W Z ≤ h ∧ CompressionOn t Z V ∧
    ∀ c, (t ⁻¹' {c}).ncard ≤ 1 ∨ n < branchWidth (project Z (t ⁻¹' {c})ᶜ)

/-- An identity step permits zero or one rounds in every two-step bound. -/
def IdleStep : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (h n : ℕ), WideStep U U h n

/-- Uniform finite thresholds imply the claimed sequence stability:
for any target distance a, use the threshold n on the initial distance
and on both rounds of pre-compression complement widths. -/
def StableSteps : Prop :=
  ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g →
    ∃ (K : ℕ) (G : ℕ → ℕ), Monotone G ∧
    ∀ a : ℕ, ∃ n : ℕ, ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      nonregularity U ≤ k → Minimum.Controlled U g → n < regularDistance U →
      WideStep U V h n → WideStep V W h n →
      nonregularity W ≤ K ∧ a < regularDistance W ∧
      ∀ S, min (branchWidth (project W S)) (branchWidth (project W Sᶜ)) ≤ G (cutOrder W S)

/-- Clique exclusion in both polarities persists through the two rounds. -/
def StableExclusion : Prop :=
  ∀ p h : ℕ, 3 ≤ p → ∃ q : ℕ, 3 ≤ q ∧
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      Lacks p U → WideStep U V h 0 → WideStep V W h 0 → Lacks q W

def CompressionStability : Prop :=
  CompressionBound ∧ IdleStep ∧ StableSteps ∧ StableExclusion

/-- Corollary 3.10, in finite threshold form. The width tests are on W
while the pair join may approximate either polarity of W. -/
def ExcludeJoins : Prop :=
  IdleStep ∧ ∀ (k h : ℕ) (g : ℕ → ℕ), Monotone g → ∃ a b : ℕ,
    ∀ {E M I : Type} [Fintype E] [Fintype M] [Fintype I]
      (U : Space E) (V : Space M) (W : Space I),
      nonregularity U ≤ k → Minimum.Controlled U g → a < regularDistance U →
      WideStep U V h 0 → WideStep V W h 0 → ¬ WidthJoin W h b

end GroupOptimization.GeneralDeltaIP.Paper.S3
