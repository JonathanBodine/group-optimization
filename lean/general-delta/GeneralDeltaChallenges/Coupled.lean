import GeneralDeltaChallenges.Marked

/-!
# A TU lift with auxiliary trace coordinates

We need only the projection of the coupled kernel, plus the packing
conclusion when an interior point has a bounded lift relative to a word.
All tree-specific data can be supplied behind this interface.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

variable {N h n e r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
  (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n)

/-- Projection is an isomorphism on the real kernels. -/
structure Coupled : Prop where
  tu : E.IsTotallyUnimodular
  full : LinearIndependent ℚ (overQ E).row
  embedding : Function.Injective π
  down : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 → realMatrix T *ᵥ (x ∘ π) = 0
  up : ∀ y : Fin N → ℝ, realMatrix T *ᵥ y = 0 →
    ∃ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ∧ x ∘ π = y
  faithful : ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 → x ∘ π = 0 → x = 0

/-- The difference to the centre is in the original orientation.
Changing signs at its ones leaves the auxiliary traces unchanged. -/
def Near (z : Fin N → ℤ) (d B : ℕ) : Prop :=
  ∃ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ∧
    InFace T univ d (x ∘ π + realGain z) ∧ ∀ j, |x j| ≤ 1 + (B : ℝ)

def TraceCenter : Prop :=
  ∀ {N h n e r d M : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n) (W : Matrix (Fin r) (Fin N) ℤ),
    0 < M → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    Coupled T E π → (∃ y, InFace T univ d y) →
    ∃ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) ∧ T *ᵥ z = 0 ∧
      (∀ i, (M : ℤ) ∣ (W *ᵥ z) i) ∧ Near T E π z d (M^r)

/-- The joint consequence of proper sum trees, TU of the coupled
system, and 7ad1f34543c455c8. Labels are residues in (ℤ/M)^r. -/
def CenteredPacking : Prop :=
  ∀ r d M p : ℕ, 0 < d → 0 < M → M < p → p.Prime →
    ∃ b : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ),
      0 < N → T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
      ∃ (n e : ℕ) (E : Matrix (Fin e) (Fin n) ℤ) (π : Fin N → Fin n),
        Coupled T E π ∧ ∀ z : Fin N → ℤ, (∀ i, z i = 0 ∨ z i = 1) →
          T *ᵥ z = 0 → Near T E π z d (M^r) →
          let U := Matrix.of fun i j ↦ T i j * (1 - 2 * z j)
          ∀ (W : Matrix (Fin r) (Fin N) ℤ) (c : Fin N → ℤ), NullValue U W c M →
            Packed (Marked U c p) b

def CenteredReduction : Prop := CenteredPacking → ResidueWidth

def PackingInputs : Prop := PositivePacking → CenteredPacking → GeneralSplitting ∧ GeneralLift

end GroupOptimization.GeneralDeltaIP.Gain
