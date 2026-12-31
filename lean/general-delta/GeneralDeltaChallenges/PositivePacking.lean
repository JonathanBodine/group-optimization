import GeneralDeltaChallenges.Residual

/-!
# Packing positive circuits and covering positive words

The packing assumption is isolated from the width argument. It is
the uniform packing estimate of 673fe9935ac51d77 on the allowed
columns. Families may repeat a circuit, with all its weights charged.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))

def PositiveWord (x : Fin N → ℤ) : Prop :=
  On F x ∧ (∀ i, x i = 0 ∨ x i = 1) ∧ T *ᵥ x = 0 ∧ x ≠ 0

/-- Indicator of a nonempty minimal support in the real nonnegative kernel. -/
def PositiveCircuit (x : Fin N → ℤ) : Prop :=
  PositiveWord T F x ∧ ∀ y : Fin N → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 →
    realMatrix T *ᵥ y = 0 → (∀ i, x i = 0 → y i = 0) → ∀ i, y i = 0 → x i = 0

def PackLimit (k : ℕ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → Fin N → ℤ), (∀ j, PositiveWord T F (f j)) →
    (∀ i, ∑ j, f j i ≤ 1) → m ≤ k

def Packed (P : (Fin N → ℤ) → Prop) (b : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → Fin N → ℤ) (w : ι → ℝ),
    (∀ j, P (f j)) → (∀ j, 0 ≤ w j) → (∀ i, ∑ j, w j * (f j i : ℝ) ≤ 1) →
      ∑ j, w j ≤ (b : ℝ)

def PositivePacking : Prop :=
  ∀ k : ℕ, ∃ b : ℕ, 0 < b ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (F : Finset (Fin N)), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    PackLimit T F k → Packed (PositiveCircuit T F) b

def WordCover (b : ℕ) : Prop :=
  ∃ c : Fin N → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ (b : ℝ) ∧
    ∀ x, PositiveWord T F x → 1 ≤ c ⬝ᵥ realGain x

def PackingReduction : Prop :=
  ∀ {N h b : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    Packed (PositiveCircuit T F) b → WordCover T F b

def UnionPacking : Prop :=
  ∀ {N h m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → ∀ (f : Fin m → Fin N → ℤ),
    Maximum T z f → ∀ A : Finset (Fin m), PackLimit T (unionSupport f A) A.card

/-- A small real lift with integral gain has gain zero under a bounded
fractional cover. The equation matrix retains its original labels. -/
def NoSmallGain : Prop :=
  ∀ {N h r b d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    BoundedStack T W d → ∀ F : Finset (Fin N), WordCover T F b →
      ∀ (x : Fin N → ℝ) (v : Fin r → ℤ), On F x →
        (∀ i, 0 ≤ x i ∧ x i ≤ 1 / (((b : ℝ) + 1) * d.factorial)) →
        realMatrix T *ᵥ x = 0 → realMatrix W *ᵥ x = realGain v → v = 0

def ThinViaPacking : Prop := PositivePacking → ThinSupports

def SplittingViaPacking : Prop :=
  PositivePacking → ResidueWidth → GeneralSplitting ∧ GeneralLift

end GroupOptimization.GeneralDeltaIP.Gain
