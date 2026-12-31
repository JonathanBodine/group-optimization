import GeneralDeltaChallenges.SignedExtension
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.ThinTransport.Results

/-!
# Pinning coordinates in a totally unimodular system

Append a unit row for each prescribed zero. These equations preserve total
unimodularity. A rational row basis of the augmented matrix then has the
same real kernel and full row rank.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

/-- Number the rows and retain an independent spanning subset. -/
private theorem select_rows {ι : Type} [Fintype ι] {n : ℕ}
    (A : Matrix ι (Fin n) ℤ) (tu : A.IsTotallyUnimodular) :
    ∃ (s : ℕ) (E : Matrix (Fin s) (Fin n) ℤ),
      E.IsTotallyUnimodular ∧ LinearIndependent ℚ (overQ E).row ∧
      ∀ x : Fin n → ℝ, realMatrix E *ᵥ x = 0 ↔ realMatrix A *ᵥ x = 0 := by
  let σ := (Fintype.equivFin ι).symm
  let B := A.submatrix σ id
  obtain ⟨s, f, full, span⟩ := Cap.exists_presentation_submatrix B
  refine ⟨s, B.submatrix f id, (tu.submatrix σ id).submatrix f id, full, ?_⟩
  intro x
  refine Iff.trans (b := realMatrix B *ᵥ x = 0)
    ⟨real_kernel_mono span.ge, real_kernel_mono span.le⟩ ?_
  change (realMatrix A *ᵥ x) ∘ σ = 0 ↔ realMatrix A *ᵥ x = 0
  constructor
  · intro eq
    funext i
    obtain ⟨j, rfl⟩ := σ.surjective i
    exact congrFun eq j
  · intro eq
    rw [eq]
    rfl

theorem pinSystem : PinSystem := by
  intro n e A tu J
  let U : Matrix J (Fin n) ℤ := Matrix.of fun i ↦ Pi.single i.val 1
  have aug : (fromRows A U).IsTotallyUnimodular :=
    tu.fromRows_unitlike (fun _ i ↦ ⟨i.val, 1, rfl⟩)
  obtain ⟨s, E, he, full, ker⟩ := select_rows _ aug
  refine ⟨s, E, he, full, ?_⟩
  intro x
  have pin (i : J) : (realMatrix (fromRows A U) *ᵥ x) (Sum.inr i) = x i.val := by
    have row : realMatrix (fromRows A U) (Sum.inr i) = Pi.single i.val 1 := by
      funext j
      simp [realMatrix, U, Pi.single_apply]
    rw [mulVec, row, single_dotProduct, one_mul]
  rw [ker]
  constructor
  · intro h
    refine ⟨funext fun i ↦ congrFun h (Sum.inl i), fun i hi ↦ ?_⟩
    exact (pin ⟨i, hi⟩).symm.trans (congrFun h _)
  · rintro ⟨h, hz⟩
    funext i
    cases i with
    | inl j => exact congrFun h j
    | inr j => exact (pin j).trans (hz j j.property)

end GroupOptimization.GeneralDeltaIP.Packing
