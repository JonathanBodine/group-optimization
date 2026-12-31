import GeneralDeltaChallenges.PortSubstitute
import GeneralDeltaIP.Display.Comparison

/-! # Eliminating an empty row block and comparing the two displays -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Schur GroupConstrainedIP.MinorBounds

theorem permute {R S E F : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    (M : Matrix R E ℚ) (e : S ≃ R) (f : F ≃ E) :
    magnitudes (M.submatrix e f) = magnitudes M := by
  ext d
  constructor
  · rintro ⟨nz,g,hg⟩
    refine ⟨nz,f ∘ g ∘ e.symm,?_⟩
    have eq : (M.submatrix id (f ∘ g ∘ e.symm)).submatrix e e =
        (M.submatrix e f).submatrix id g := by
      ext i j
      simp
    rw [← det_submatrix_equiv_self e,eq,hg]
  rintro ⟨nz,g,hg⟩
  refine ⟨nz,f.symm ∘ g ∘ e,?_⟩
  have eq : (M.submatrix e f).submatrix id (f.symm ∘ g ∘ e) =
      (M.submatrix id g).submatrix e e := by
    ext i j
    simp
  rw [eq,det_submatrix_equiv_self,hg]

theorem substituteOf (c : Collapse) : Substitute := by
  intro E Y _ p t A B u v f g ch C
  let e : (Fin t ⊕ Fin 0) ≃ Fin t := Equiv.sumEmpty _ _
  let d := Equiv.sumCongr (Equiv.refl (Fin p)) e
  let C' := C.submatrix e id
  have left : (fromBlocks A 0 B C).submatrix d (Equiv.refl _) = block A B C' := by
    ext (i|i|i) (j|j)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact Fin.elim0 i
    exact Fin.elim0 i
  have right : ((namedMatrix u v).fromCols C).submatrix e (Equiv.refl _) =
      (namedMatrix (padded t 0 u) (padded t 0 v)).fromCols C' := by
    ext (i|i) (j|j)
    · fin_cases j <;> rfl
    · rfl
    · exact Fin.elim0 i
    exact Fin.elim0 i
  rw [← permute (fromBlocks A 0 B C) d (Equiv.refl _),left,c ch C',← right,permute]

theorem spectraOf (s : Substitute) : Spectra := by
  intro E Y _ _ p t A B u v f g ch C h
  let M := (namedMatrix u v).fromCols C
  have eq := s ch C
  have ne : (magnitudes (fromBlocks A 0 B C)).Nonempty := by
    rw [eq]
    obtain ⟨I,hi⟩ := (independent_iff_square Mᵀ).mp h
    rw [← transpose_submatrix,det_transpose] at hi
    exact ⟨_,abs_ne_zero.mpr hi,I,rfl⟩
  refine ⟨?_,Display.spectrum_eq eq ne,Display.rho_eq eq ne⟩
  obtain ⟨_,nz,I,rfl⟩ := ne
  let eval : (E ⊕ Y → ℚ) →ₗ[ℚ] (Fin p ⊕ Fin t → ℚ) :=
    { toFun := fun x ↦ x ∘ I
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply LinearIndependent.of_comp eval
  exact linearIndependent_rows_of_det_ne_zero
    (A := (fromBlocks A 0 B C).submatrix id I) (abs_ne_zero.mp nz)

end GroupOptimization.GeneralDeltaIP.PortMinor
