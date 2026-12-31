import GeneralDeltaChallenges.Frame
import GeneralDeltaIP.SignedCopies.Stack

/-!
# Stability of both raw minor bounds

Signs preserve the absolute determinant of each square submatrix.
Surjective copying preserves a pivot by choosing a copy of each pivot
column, and every new maximal minor is an old one with repetitions.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J (Fin N) ℤ}

theorem MaxMinors.reorient (s : MaxMinors A d) {σ : Fin N → ℤ}
    (sign : ∀ i, |σ i| = 1) : MaxMinors (SignedCopies.orient A σ) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    exact ⟨I, by rw [← abs_ne_zero, SignedCopies.orient_minor _ sign, abs_ne_zero]; exact hi⟩
  intro I
  rw [← Int.ofNat_le, Int.natCast_natAbs, SignedCopies.orient_minor _ sign,
    ← Int.natCast_natAbs, Int.ofNat_le]
  exact s.bound I

theorem MaxMinors.copies (s : MaxMinors A d) {π : Fin n → Fin N}
    (surj : Function.Surjective π) : MaxMinors (A.submatrix id π) d := by
  constructor
  · obtain ⟨I, hi⟩ := s.pivot
    obtain ⟨ρ, inv⟩ := surj.hasRightInverse
    have eq : (A.submatrix id π).submatrix id (ρ ∘ I) = A.submatrix id I := by
      ext i j
      simp [inv _]
    exact ⟨ρ ∘ I, by rwa [eq]⟩
  exact fun I ↦ s.bound (π ∘ I)

theorem Frame.reorient (s : Frame T W d) {σ : Fin N → ℤ} (sign : ∀ i, |σ i| = 1) :
    Frame (signedCols T σ) (signedCols W σ) d := by
  have eq : fromRows (signedCols T σ) (signedCols W σ) =
      SignedCopies.orient (fromRows T W) σ := by
    ext (i | i) j <;> rfl
  exact ⟨s.top.reorient sign, by rw [eq]; exact s.joint.reorient sign⟩

theorem Frame.copies (s : Frame T W d) {π : Fin n → Fin N} (surj : Function.Surjective π) :
    Frame (T.submatrix id π) (W.submatrix id π) d := by
  have eq : fromRows (T.submatrix id π) (W.submatrix id π) =
      (fromRows T W).submatrix id π := by
    ext (i | i) j <;> rfl
  exact ⟨s.top.copies surj, by rw [eq]; exact s.joint.copies surj⟩

end GroupOptimization.GeneralDeltaIP.Gain
