import GeneralDeltaChallenges.GainHull

/-!
# From bounded width to loss of a gain dimension

The residual estimate is independent of the number of gains. The width
test uses only binary words. A linear form optimized on a TU face can
always be optimized by a word on that face.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def SparseResidual : Prop :=
  ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ), T.IsTotallyUnimodular →
    ∀ (c : Fin N → ℤ) (K : ℕ),
      (∀ x : Fin N → ℝ, (∀ i, |x i| ≤ 1) → realMatrix T *ᵥ x = 0 →
        realGain c ⬝ᵥ x ≤ (K : ℝ)) →
      ∃ z : Fin N → ℤ, (univ.filter (fun i ↦ z i ≠ 0)).card ≤ K ∧
        (fun i ↦ ((c i - z i : ℤ) : ℚ)) ∈ Cap.rowSpace T

/-- Robust rank on the support forces large width of ordinary word gains.
The assertion is uniform in the number of gain rows and both sizes of T. -/
def FullWidth : Prop :=
  ∀ d : ℕ, ∀ K : ℝ, 0 < K → ∃ c : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d → ∀ F : Finset (Fin N),
      (∀ S : Finset (Fin N), S.card ≤ c → gainRank T W (F \ S) = r) →
      (∃ y, InFace T F d y) → Wide (sites T W F 1) K

/-- The finite-threshold version of ca1729fc9f7fa12c, using ordinary
word gains in the antecedent. It suffices to use the half-box margin
and gain ranks at least two. -/
def ResidueWidth : Prop :=
  ∀ r d Q : ℕ, 2 ≤ r → 0 < d → 0 < Q → ∀ K : ℝ, 0 < K →
    ∃ H : ℝ, 0 < H ∧ ∀ {N h : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
      (W : Matrix (Fin r) (Fin N) ℤ), BoundedStack T W d →
      (∃ y, InFace T univ d y) → Wide (sites T W univ 1) H → Wide (sites T W univ Q) K

def WidthReduction : Prop := ResidueWidth → RobustWidth

/-- Full gain rank on a restriction allows the original gains to be
retained. Only the dependent equation rows are removed. -/
def FullRestriction : Prop :=
  ∀ {N h r d : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
    BoundedStack T W d → ∀ F : Finset (Fin N), gainRank T W F = r →
    ∃ (t : ℕ) (U : Matrix (Fin t) (Fin F.card) ℤ),
      Cap.rowSpace U = Cap.rowSpace (restrictCols F T) ∧
      BoundedStack U (restrictCols F W) d

end GroupOptimization.GeneralDeltaIP.Gain
