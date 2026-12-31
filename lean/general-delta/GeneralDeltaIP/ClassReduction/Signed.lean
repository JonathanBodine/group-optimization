import GeneralDeltaIP.ClassReduction.Frame
import GeneralDeltaIP.SignedCopies.Results
import GeneralDeltaIP.CutEquivalence.Results

/-!
# Signed cuts in a copy-closed family

Orient every coordinate using the sign of the given word, keeping
a unit sign at zero. Copy the resulting columns surjectively, with
one inactive copy at each zero. The closure hypothesis is applied
once to the combined operation.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix

variable {N n h r a d B : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
  {W : Matrix (Fin r) (Fin N) ℤ} {P : Family}

open GroupOptimization.GeneralDeltaIP.Lattice SignedCopies

theorem signedCols_mul (T : Matrix (Fin h) (Fin N) ℤ) (σ y : Fin N → ℤ) :
    signedCols T σ *ᵥ y = T *ᵥ (fun i ↦ σ i * y i) := orient_mul T σ y

theorem ClassWords.proper (cut : ClassWords P a d B) (closed : CopyClosed P)
    (hr : r ≤ a) (frame : Frame T W d) (fit : Fits P T) : ProperCuts T W B := by
  intro u p q n ht hp hw large
  let σ := fun i ↦ direction (u i)
  let w := fun i ↦ (u i).natAbs
  let z := Bits.expand w (fun i ↦ (w i : ℤ))
  have sign : ∀ i, |σ i| = 1 := fun i ↦ SignedCopies.unit _
  have binary (i) : z i = 0 ∨ z i = 1 := by
    unfold z Bits.expand
    split <;> simp
  have recover : (fun i ↦ σ i * Bits.collect w z i) = u := by
    have he : Bits.collect w z = fun i ↦ (w i : ℤ) :=
      Bits.collect_expand (fun _ ↦ ⟨by positivity, le_rfl⟩)
    rw [he]
    exact funext fun i ↦ restore (u i)
  have surj := Bits.label_surjective w
  have copied := (frame.reorient sign).copies surj
  have member := closed T fit σ sign _ surj
  obtain ⟨y, j, small, lt, ker, gain, sub⟩ := cut _ _ hr copied member z p q n binary
    (by rw [Bits.mulVec, signedCols_mul, recover, ht]) hp
    (by rw [Bits.mulVec, signedCols_mul, recover, hw]) large
  rw [Bits.mulVec, signedCols_mul] at ker gain
  refine ⟨_, j, small, lt, ker, gain, ?_⟩
  have allowed := Bits.allowed_iff (w := w) (y := y) |>.mpr (fun i ↦
    ⟨(sub i).1, (sub i).2.trans (Bits.expand_bounds (w := w)
      (x := fun i ↦ (w i : ℤ)) (fun _ ↦ le_rfl) i).2⟩)
  exact fun i ↦ conform (Bits.count_bounds allowed i)

theorem ClassWords.splitting (cut : ClassWords P a d B) (closed : CopyClosed P)
    (pos : 0 < B) : ClassSplitting P a d :=
  ⟨B, pos, fun T W hr frame fit ↦
    (cutEquivalence T W pos).mp (cut.proper closed hr frame fit)⟩

end GroupOptimization.GeneralDeltaIP.Gain
