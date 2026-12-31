import GeneralDeltaIP.Schur.Selection

/-! # Transferring full minors via the public residual columns

In one direction each residual record need only be contained in a record
on the new wing. We transport the selected columns in their original order
and keep all exterior labels. The transferred determinant itself rules
out repetitions when the original magnitude is nonzero.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Schur

open Matrix

variable {X X' Y : Type} {p p' t q : ℕ}
  {A : Matrix (Fin p) X ℚ} {B : Matrix (Fin t) X ℚ}
  {A' : Matrix (Fin p') X' ℚ} {B' : Matrix (Fin t) X' ℚ}
  {I : Fin p → X} {I' : Fin p' → X'}

theorem remaining_mono (C : Matrix (Fin t ⊕ Fin q) Y ℚ)
    (h : Set.range (residual A B I).col ⊆ Set.range (residual A' B' I').col) :
    magnitudes (remaining A B C I) ⊆ magnitudes (remaining A' B' C I') := by
  have hx (x : X) : ∃ x' : X', (residual A' B' I').col x' = (residual A B I).col x :=
    h ⟨x, rfl⟩
  choose g hg using hx
  have he (f : Fin t ⊕ Fin q → X ⊕ Y) :
      (remaining A' B' C I').submatrix id (Sum.map g id ∘ f) =
        (remaining A B C I).submatrix id f := by
    ext i j
    simp only [submatrix_apply, Function.comp_apply, id_eq]
    cases f j with
    | inr y => rfl
    | inl x =>
      cases i with
      | inl i => exact congrFun (hg x) i
      | inr i => rfl
  rintro d ⟨hd, f, hf⟩
  exact ⟨hd, Sum.map g id ∘ f, by rw [he, hf]⟩

theorem block_mono (C : Matrix (Fin t ⊕ Fin q) Y ℚ)
    (hA : unitFull A) (hA' : unitFull A')
    (h : ∀ S ∈ records A B, ∃ S' ∈ records A' B', S ⊆ S') :
    magnitudes (block A B C) ⊆ magnitudes (block A' B' C) := by
  intro d hd
  obtain ⟨I, hI, hm⟩ := (mem_magnitudes_iff hA B C d).mp hd
  obtain ⟨_, ⟨I', hI', rfl⟩, hs⟩ := h _ ⟨I, hI, rfl⟩
  exact (mem_magnitudes_iff hA' B' C d).mpr ⟨I', hI', remaining_mono C hs hm⟩

theorem schurTransfer : SchurTransfer := by
  intro X X' Y p p' t q A B A' B' C hA hA' h
  exact Set.Subset.antisymm
    (block_mono C hA hA' fun S hS => ⟨S, h ▸ hS, Set.Subset.rfl⟩)
    (block_mono C hA' hA fun S hS => ⟨S, h.symm ▸ hS, Set.Subset.rfl⟩)

end GroupOptimization.GeneralDeltaIP.Schur
