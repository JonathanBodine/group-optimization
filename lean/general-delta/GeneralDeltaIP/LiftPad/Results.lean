import GeneralDeltaChallenges.RankLift

/-! # Reading and restoring the retained coordinates of a lift -/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N : ℕ} {J : Type} {F : Finset (Fin N)}

/-- The discarded coordinates have zero contribution to every row. -/
private theorem restrict_mul {K : Type} [Semiring K] (A : Matrix J (Fin N) K)
    {x : Fin N → K} (hx : On F x) :
    A.submatrix id (F.orderEmbOfFin rfl) *ᵥ (x ∘ F.orderEmbOfFin rfl) = A *ᵥ x := by
  funext j
  change (∑ i, A j (F.orderEmbOfFin rfl i) * x (F.orderEmbOfFin rfl i)) =
    ∑ i, A j i * x i
  calc
    _ = ∑ i ∈ F, A j i * x i := by
      refine sum_bij (fun i _ ↦ F.orderEmbOfFin rfl i)
        (fun i _ ↦ F.orderEmbOfFin_mem rfl i)
        (fun _ _ _ _ he ↦ (F.orderEmbOfFin rfl).injective he) ?_ (fun _ _ ↦ rfl)
      intro i hi
      have hm : i ∈ Set.range (F.orderEmbOfFin rfl) := by rw [range_orderEmbOfFin]; exact hi
      obtain ⟨k, rfl⟩ := hm
      exact ⟨k, mem_univ _, rfl⟩
    _ = _ := sum_subset (subset_univ F) fun i _ hi ↦ mul_eq_zero_of_right _ (hx i hi)

theorem restrict_real (A : Matrix J (Fin N) ℤ) {x : Fin N → ℝ} (hx : On F x) :
    realMatrix (restrictCols F A) *ᵥ (x ∘ F.orderEmbOfFin rfl) = realMatrix A *ᵥ x :=
  restrict_mul (realMatrix A) hx

theorem restrict_int (A : Matrix J (Fin N) ℤ) {x : Fin N → ℤ} (hx : On F x) :
    restrictCols F A *ᵥ (x ∘ F.orderEmbOfFin rfl) = A *ᵥ x :=
  restrict_mul A hx

/-- Invert the order of the retained coordinates and pad by zero elsewhere. -/
theorem pad_word (F : Finset (Fin N)) (y : Fin F.card → ℤ)
    (hy : ∀ i, y i = 0 ∨ y i = 1) :
    ∃ z : Fin N → ℤ, On F z ∧ (∀ i, z i = 0 ∨ z i = 1) ∧ z ∘ F.orderEmbOfFin rfl = y := by
  let e := F.orderIsoOfFin rfl
  let z := fun i ↦ if h : i ∈ F then y (e.symm ⟨i, h⟩) else 0
  refine ⟨z, fun i hi ↦ by simp [z, hi], ?_, ?_⟩
  · intro i
    unfold z
    split
    · exact hy _
    · exact .inl rfl
  funext i
  change z (e i).val = y i
  simp [z, (e i).property]

end GroupOptimization.GeneralDeltaIP.Gain
