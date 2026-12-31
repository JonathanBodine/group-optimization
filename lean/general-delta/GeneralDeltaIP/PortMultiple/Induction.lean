import GeneralDeltaChallenges.PortMultiple
import GeneralDeltaIP.PortSubstitute.Reduce
import GeneralDeltaIP.PortVolumes.Results

/-! # Eliminating a finite family of disjoint private blocks -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Schur GroupConstrainedIP.MinorBounds

theorem peel : Peel := by
  intro I Y _ _ E _ p t i P C
  rw [← volumeRange,← volumeRange]
  apply congrArg volumes
  ext z
  constructor
  · rintro ⟨(⟨j,k⟩|y),rfl⟩
    · by_cases e : j = i
      · subst j
        exact ⟨.inr (.inl k),rfl⟩
      exact ⟨.inl (⟨j,e⟩,k),rfl⟩
    exact ⟨.inr (.inr y),rfl⟩
  rintro ⟨(⟨j,k⟩|k|y),rfl⟩
  · exact ⟨.inl (j.val,k),rfl⟩
  · exact ⟨.inl (i,k),rfl⟩
  exact ⟨.inr y,rfl⟩

private theorem empty {I Y : Type} [Fintype I] [DecidableEq I] [IsEmpty I]
    {E : I → Type} {p : I → ℕ} {t : ℕ} (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :
    magnitudes (expanded P C) = magnitudes (compact P C) := by
  let e : Fin t ≃ (Fin t ⊕ Rows p) := (Equiv.sumEmpty _ _).symm
  let f : Y ≃ ((Σ i, E i) ⊕ Y) := (Equiv.emptySum _ _).symm
  let g : Y ≃ ((I × Fin 3) ⊕ Y) := (Equiv.emptySum _ _).symm
  have h₁ : (expanded P C).submatrix e f = C := by ext; rfl
  have h₂ : (compact P C).submatrix (Equiv.refl _) g = C := by ext; rfl
  rw [← permute _ e f,h₁,← permute (compact P C) (Equiv.refl _) g,h₂]

theorem multipleOf (h : Expose) : Multiple := by
  intro I Y _ _ E _ p t P C good
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I Y with
  | ind n ih =>
    cases isEmpty_or_nonempty I with
    | inl none => exact empty P C
    | inr some =>
      obtain ⟨i⟩ := some
      have small : Fintype.card {j // j ≠ i} < n :=
        hn ▸ Fintype.card_subtype_lt (x := i) (by simp)
      rw [h i P C (good i),peel i P C]
      exact ih _ small (tail i P) (attached i P C) (fun j ↦ good j.val) rfl

theorem multipleSpectraOf (h : Multiple) : MultipleSpectra := by
  intro I Y _ _ _ E _ p t P C good full
  have eq := h P C good
  have ne : (magnitudes (expanded P C)).Nonempty := by
    rw [eq]
    obtain ⟨J,hJ⟩ := (independent_iff_square (compact P C)ᵀ).mp full
    rw [← transpose_submatrix,det_transpose] at hJ
    exact ⟨_,abs_ne_zero.mpr hJ,J,rfl⟩
  refine ⟨?_,Display.spectrum_eq eq ne,Display.rho_eq eq ne⟩
  obtain ⟨_,nz,J,rfl⟩ := ne
  let eval : ((Σ i, E i) ⊕ Y → ℚ) →ₗ[ℚ] (Fin t ⊕ Rows p → ℚ) :=
    { toFun := fun x ↦ x ∘ J
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearIndependent.of_comp eval
  exact linearIndependent_rows_of_det_ne_zero
    (A := (expanded P C).submatrix id J) (abs_ne_zero.mp nz)

end GroupOptimization.GeneralDeltaIP.PortMinor
