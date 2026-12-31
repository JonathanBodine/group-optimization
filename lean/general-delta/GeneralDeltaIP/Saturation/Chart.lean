import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Completing chart minors

If some columns form the identity then any minor on distinct rows equals
a full minor, by adjoining the identity columns indexed by omitted rows.
This works over a commutative ring and in rank zero.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Saturation

open Matrix

variable {R ι : Type} [CommRing R] {r k : ℕ} {T : Matrix (Fin r) ι R} {I : Fin r → ι}

theorem exists_full_minor_eq_of_identity (ht : T.submatrix id I = 1)
    (f : Fin k → Fin r) (g : Fin k → ι) (hf : Function.Injective f) :
    ∃ J : Fin r → ι, (T.submatrix id J).det = (T.submatrix f g).det := by
  classical
  let C := {i : Fin r // i ∉ Set.range f}
  let e : Fin k ⊕ C ≃ Fin r :=
    ((Equiv.ofInjective f hf).sumCongr (Equiv.refl C)).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range f))
  let J := Sum.elim g (fun i : C => I i.val) ∘ e.symm
  have hl (i : Fin k) : e (.inl i) = f i := rfl
  have hr (i : C) : e (.inr i) = i.val := rfl
  have hjl (i : Fin k) : J (f i) = g i := by rw [← hl]; simp [J]
  have hjr (i : C) : J i.val = I i.val := by
    change J (e (.inr i)) = I i.val
    simp [J]
  have hide (i j : Fin r) : T i (I j) = if i = j then 1 else 0 := by
    change T.submatrix id I i j = _
    rw [ht, Matrix.one_apply]
  have heq : (T.submatrix id J).submatrix e e =
      fromBlocks (T.submatrix f g) 0 (T.submatrix (fun i : C => i.val) g) 1 := by
    ext (i | i) (j | j) <;> simp only [submatrix_apply, id_eq, hjl, hjr, hl, hr,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂]
    · rw [hide, ite_eq_right (show f i ≠ j.val from fun h => j.property ⟨i, h⟩)]
      rfl
    · simp only [hide, Matrix.one_apply, Subtype.val_inj]
  refine ⟨J, ?_⟩
  rw [← det_submatrix_equiv_self e, heq, det_fromBlocks_zero₁₂, det_one, mul_one]

theorem isTotallyUnimodular_of_identity (ht : T.submatrix id I = 1)
    (h : ∀ J : Fin r → ι, (T.submatrix id J).det ∈ Set.range SignType.cast) :
    T.IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  by_cases hf : Function.Injective f
  · obtain ⟨J, hJ⟩ := exists_full_minor_eq_of_identity ht f g hf
    exact hJ ▸ h J
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hf
    rw [det_zero_of_row_eq hne (by ext; simp [hij])]
    exact ⟨0, rfl⟩

end GroupOptimization.GeneralDeltaIP.Saturation
