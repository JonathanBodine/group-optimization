import GeneralDeltaChallenges.SheetModel
import GeneralDeltaIP.ConeWidth.Results

/-! # Transferring the zero-residue test to the two parts of a sheet model

Pad a word of the regular core by zeros. For a sheet test, add the
literal terms and use the model's word property. The sum of their
labels vanishes precisely when the resulting gains are divisible.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.ModelPins

open Matrix Finset

variable {N h r M d l H : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {F : Finset (Fin N)} {W : Matrix (Fin r) (Fin N) ℤ} {a : Fin r → ℤ}

def Test (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    (F : Finset (Fin N)) (M : ℕ) (a : Fin r → ℤ) : Prop :=
  ∀ x : Fin N → ℤ, On F x → (∀ i, x i = 0 ∨ x i = 1) → T *ᵥ x = 0 →
    (∀ j, (M : ℤ) ∣ (W *ᵥ x) j) → a ⬝ᵥ (W *ᵥ x) = 0

theorem core (D : SheetModel T F d l H) (test : Test T W F M a) :
    ConeWidth.Kill (restrictCols D.core T) (restrictCols D.core W) M a := by
  intro x box ker dv
  obtain ⟨z, hz, bz, rfl⟩ := pad_word D.core x box
  rw [restrict_int T hz] at ker
  simp only [restrict_int W hz] at dv ⊢
  exact test z (fun i hi ↦ hz i (fun e ↦ hi (D.subset e))) bz ker dv

theorem sheet (D : SheetModel T F d l H) (test : Test T W F M a)
    (i) (X) (hx : D.chart.Test i X)
    (zero : (∑ v ∈ X, fun j ↦ ((W *ᵥ D.term v) j : ZMod M)) = 0) :
    ∑ v ∈ X, a ⬝ᵥ (W *ᵥ D.term v) = 0 := by
  obtain ⟨onF, box, ker⟩ := D.word i X hx
  rw [← dotProduct_sum, ← mulVec_sum]
  refine test _ onF box ker (fun j ↦ ?_)
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
  rw [mulVec_sum, Finset.sum_apply, Int.cast_sum]
  simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun zero j

end GroupOptimization.GeneralDeltaIP.Gain.ModelPins
