import GeneralDeltaChallenges.Patch
import GeneralDeltaChallenges.ClassStep

/-!
# An interface between signed potentials and gain recovery

The regular coordinates and the literal readings are evaluated on the
original columns. A height can be forced to zero by zeroing an anchor,
usually a short path to ground. All tests give supported words.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))

structure SheetModel (d l H : ℕ) where
  V : Type
  [finite : Fintype V]
  core : Finset (Fin N)
  subset : core ⊆ F
  regular : Fits TUFamily (restrictCols core T)
  chart : Patch V l
  good : chart.Good (fraction d) H
  ref : chart.Reference (fraction d) H
  term : V → Fin N → ℤ
  anchor : V → Finset (Fin N)
  size : ∀ v, (anchor v).card ≤ H
  word : ∀ i X, chart.Test i X →
    let z := ∑ v ∈ X, term v
    On F z ∧ (∀ j, z j = 0 ∨ z j = 1) ∧ T *ᵥ z = 0
  read : ∀ x, Cone T F x → ∃ (u : Fin N → ℝ) (p : V → ℝ),
    Cone T core u ∧ (∀ i, u i ≤ x i) ∧
    x = u + ∑ v, p v • realGain (term v) ∧
    (∀ v, 0 ≤ p v) ∧ chart.Positive p ∧
    (∀ v, (∀ i ∈ anchor v, x i = 0) → p v = 0) ∧
    ((∀ i ∈ F, fraction d ≤ x i ∧ x i ≤ 1) → chart.Rising p (fraction d) H)

def ModelSupport : Prop :=
  ∀ {N h d l H : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    SheetModel T F d l H → ScaledFace T F d ((l+1)*H+1)

def ModelPins : Prop :=
  ∀ r d l H M : ℕ, 0 < d → 0 < M → ∃ k : ℕ, ∀ {N h : ℕ}
    (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ), Frame T W d →
    ∀ F : Finset (Fin N), SheetModel T F d l H → ∀ a : Fin r → ℤ,
      (∀ x : Fin N → ℤ, On F x → (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
        (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) → a ⬝ᵥ (W *ᵥ x) = 0) →
      ∃ S : Finset (Fin N), S.card ≤ k ∧
        ∀ x, Cone T (F \ S) x → realGain a ⬝ᵥ (realMatrix W *ᵥ x) = 0

def HasSheets (P Q : Family) (d : ℕ) : Prop :=
  ∃ l H c : ℕ, ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), Fits P T →
    ∀ F : Finset (Fin N), (∃ y, InFace T F d y) →
      (∃ S : Finset (Fin N), S.card ≤ c ∧ Fits Q (restrictCols (F \ S) T)) ∨
      Nonempty (SheetModel T F d l H)

def SheetLift : Prop :=
  ∀ (P Q : Family) (a d : ℕ), 0 < d → RestrictClosed P →
    ClassSplitting P a d → ClassLift Q a d → HasSheets P Q d → ClassLift P a d

end GroupOptimization.GeneralDeltaIP.Gain
