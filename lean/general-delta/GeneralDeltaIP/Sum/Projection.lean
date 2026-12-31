import GeneralDeltaIP.Sum.Basic

/-! # Restricting the two summands independently -/

namespace GroupOptimization.GeneralDeltaIP.Binary

open Replication

variable {K ι κ α β : Type} [Field K]
variable (U : Submodule K (ι → K)) (V : Submodule K (κ → K))

theorem copies_directSum (f : α → ι) (g : β → κ) :
    copies (directSum U V) (Sum.map f g) = directSum (copies U f) (copies V g) := by
  ext x
  rw [mem_directSum]
  constructor
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨⟨_,hy,rfl⟩,⟨_,hz,rfl⟩⟩
  · rintro ⟨⟨y,hy,ey⟩,⟨z,hz,ez⟩⟩
    refine ⟨Sum.elim y z,⟨hy,hz⟩,?_⟩
    funext j
    cases j with
    | inl i => exact congrFun ey i
    | inr i => exact congrFun ez i

/-- Splitting the surviving labels by shore commutes with projection. -/
theorem project_directSum (S : Set (ι ⊕ κ)) :
    copies (project (directSum U V) S) (Equiv.subtypeSum (p := (· ∈ S))).symm =
      directSum (project U (Sum.inl ⁻¹' S)) (project V (Sum.inr ⁻¹' S)) := by
  let f : ↥(Sum.inl ⁻¹' S) → ι := Subtype.val
  let g : ↥(Sum.inr ⁻¹' S) → κ := Subtype.val
  change copies (copies (directSum U V) (Subtype.val : S → _)) _ = _
  rw [copies_comp]
  have he : (Subtype.val : S → _) ∘ (Equiv.subtypeSum (p := (· ∈ S))).symm =
      Sum.map f g := by
    funext j
    cases j <;> rfl
  rw [he]
  exact copies_directSum U V f g

end GroupOptimization.GeneralDeltaIP.Binary
