import GeneralDeltaIP.MarkedOrientation.Results
import GeneralDeltaChallenges.Marked

/-! # Null values after reorientation at a zero-residue word -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open SignedCopies Matrix

/-- The original value vanishes at the base word and at the translated
word. Their difference is the value in the reoriented coordinates. -/
theorem around_null {N h r M : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} {z : Fin N → ℤ} {a : Fin r → ℤ}
    (bz : ∀ i, z i = 0 ∨ z i = 1) (ht : T *ᵥ z = 0)
    (hz : ∀ i, (M : ℤ) ∣ (W *ᵥ z) i) (rule : NullValue T W (a ᵥ* W) M) :
    NullValue (orient T (around z)) (orient W (around z)) (a ᵥ* (orient W (around z))) M := by
  intro x bx tx hx
  obtain ⟨byz, ty⟩ := around_word bz ht bx tx
  have gain : W *ᵥ (z + around z * x) = W *ᵥ z + orient W (around z) *ᵥ x := by
    rw [mulVec_add, orient_mul]
    rfl
  have val := rule (z + around z * x) byz ty (fun i ↦ by
    rw [gain, Pi.add_apply]
    exact dvd_add (hz i) (hx i))
  rw [← dotProduct_mulVec, gain, dotProduct_add, dotProduct_mulVec,
    rule z bz ht hz, zero_add, dotProduct_mulVec] at val
  exact val

end GroupOptimization.GeneralDeltaIP.Gain
