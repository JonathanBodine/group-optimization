import GeneralDeltaIP.AstraHost.Code
import GeneralDeltaIP.ExportRegular.Minors

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Stacking circuit exports and auxiliary public columns

The pivot selection follows Flow.Export.minors, allowing extra columns
which vanish on the private rows. Such columns cannot enter a private
pivot and do not change under private elimination. -/

open GroupConstrainedIP.MinorBounds (independent_iff_square)
open Circuits

variable {h n r k : ℕ} {J : Type} {M : Mat ℤ h n} {P : Mat ℤ r n} {C : Matrix (Fin r) J ℤ}

private theorem pivot {ι : Type} {M : Matrix (Fin h) ι ℤ} {P : Matrix (Fin r) ι ℤ}
    (f : Fin h ⊕ Fin r → ι)
    (hf : ((fromRows M P).submatrix id f).det ≠ 0) :
    ∃ (I : Fin h → ι) (J : Fin r → ι), (M.submatrix id I).det ≠ 0 ∧
      |((fromRows M P).submatrix id f).det| =
        |((fromRows M P).submatrix id (Sum.elim I J)).det| := by
  let A := (fromRows M P).submatrix id f
  let B := A.map (Int.castRingHom ℚ)
  let C := B.submatrix (Sum.inl : Fin h → Fin h ⊕ Fin r) id
  have nz : B.det ≠ 0 := by
    change (A.map fun z ↦ (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hf
  have hb : LinearIndependent ℚ B.row :=
    linearIndependent_row_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr nz))
  have hc : LinearIndependent ℚ Cᵀ.col := hb.comp Sum.inl Sum.inl_injective
  obtain ⟨k, hk⟩ := (independent_iff_square Cᵀ).mp hc
  rw [← transpose_submatrix, det_transpose] at hk
  have hi : Function.Injective k := by
    intro i j he
    by_contra hn
    exact hk (det_zero_of_column_eq hn (by simp [he]))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair Sum.inl k Sum.inl_injective hi
  let J := fun j ↦ f (σ (.inr j))
  have perm : A.submatrix (Equiv.refl _) σ =
      (fromRows M P).submatrix id (Sum.elim (f ∘ k) J) := by
    ext i (j | j)
    · simp [A, hσ]
    · rfl
  refine ⟨f ∘ k, J, ?_, ?_⟩
  · change ((M.submatrix id (f ∘ k)).map fun z ↦ (z : ℚ)).det ≠ 0 at hk
    rwa [← Int.cast_det, Int.cast_ne_zero] at hk
  rw [← perm, abs_det_submatrix_equiv_equiv]


theorem full_stack (tu : M.IsTotallyUnimodular) (R : (Fin r → ℤ) → Prop)
    (old : ∀ z, Circuits.Circuit (null M) z → R (P *ᵥ z)) (extra : ∀ j, R (C.col j))
    (small : ∀ D : Mat ℤ r r, (∀ i, R (D.col i)) → |D.det| ≤ 1)
    (f : Fin h ⊕ Fin r → Fin n ⊕ J) : |((fromBlocks M 0 P C).submatrix id f).det| ≤ 1 := by
  let A := M.fromCols (0 : Matrix (Fin h) J ℤ)
  let B := P.fromCols C
  have e : fromBlocks M 0 P C = A.fromRows B := by ext (i|i) (j|j) <;> rfl
  rw [e]
  by_cases z : ((fromRows A B).submatrix id f).det = 0
  · simp [z]
  obtain ⟨I,L,hI,he⟩ := pivot f z
  have take (i : Fin h) : ∃ j, I i = Sum.inl j := by
    cases t : I i with
    | inl j => exact ⟨j,rfl⟩
    | inr j =>
      exact (hI (det_eq_zero_of_column_eq_zero i (by intro; simp [t,A]))).elim
  choose H sub using take
  have ai : A.submatrix id I = M.submatrix id H := by ext i j; simp [sub,A]
  have bi : B.submatrix id I = P.submatrix id H := by ext i j; simp [sub,B]
  rw [ai] at hI
  have inj : Function.Injective (Sum.elim I L) := by
    intro i j eq
    by_contra hn
    have hz : ((fromRows A B).submatrix id (Sum.elim I L)).det = 0 :=
      det_zero_of_column_eq hn (by simp [eq])
    rw [hz,abs_zero,abs_eq_zero] at he
    exact z he
  have hi : Function.Injective H := by
    intro i j h
    exact Sum.inl.inj (inj (a₁ := .inl i) (a₂ := .inl j) (by simp [sub,h]))
  have unit := unit_minor tu hI
  let _ := invertibleOfIsUnitDet _ unit
  let T := P.submatrix id H * ⅟(M.submatrix id H)
  let D := B.submatrix id L - T * A.submatrix id L
  have ds : ∀ i, R (D.col i) := by
    intro i
    change R (B.col (L i) - T *ᵥ A.col (L i))
    cases t : L i with
    | inl j =>
      have hj : j ∉ Set.range H := by
        rintro ⟨l,rfl⟩
        exact Sum.inl_ne_inr (inj (a₁ := .inl l) (a₂ := .inr i) (by simp [sub,t]))
      obtain ⟨v,hv,g⟩ := Flow.Export.fundamental tu hi hj P
      exact g ▸ old v hv
    | inr j =>
      change R (C.col j - T *ᵥ 0)
      rw [mulVec_zero,sub_zero]
      exact extra j
  have block : (fromRows A B).submatrix id (Sum.elim I L) =
      fromBlocks (A.submatrix id I) (A.submatrix id L)
        (B.submatrix id I) (B.submatrix id L) := by
    ext (i | i) (j | j) <;> rfl
  have hu : |(M.submatrix id H).det| = 1 := by rcases Int.isUnit_iff.mp unit with h|h <;> simp [h]
  rw [he,block,ai,bi,det_fromBlocks₁₁,abs_mul,hu,one_mul]
  exact small D ds

theorem stack_tu (tu : M.IsTotallyUnimodular)
    (units : ∃ I : (Fin h ⊕ Fin r) → (Fin n ⊕ J), (fromBlocks M 0 P C).submatrix id I = 1)
    (R : (Fin r → ℤ) → Prop)
    (old : ∀ z, Circuits.Circuit (null M) z → R (P *ᵥ z)) (extra : ∀ j, R (C.col j))
    (small : ∀ D : Mat ℤ r r, (∀ i, R (D.col i)) → |D.det| ≤ 1) :
    (fromBlocks M 0 P C).IsTotallyUnimodular := by
  obtain ⟨I,hi⟩ := units
  let A := fromBlocks M 0 P C
  let e : (Fin h ⊕ Fin r) ≃ Fin (h+r) := finSumFinEquiv
  have iden : (A.submatrix e.symm id).submatrix id (I ∘ e.symm) = 1 := by
    change (A.submatrix id I).submatrix e.symm e.symm = 1
    rw [show A.submatrix id I = 1 from hi,submatrix_one _ e.symm.injective]
  have hz : (A.submatrix e.symm id).IsTotallyUnimodular := by
    apply Saturation.isTotallyUnimodular_of_identity iden
    intro g
    rw [sign_iff_abs_le,← det_submatrix_equiv_self e]
    have eq : ((A.submatrix e.symm id).submatrix id g).submatrix e e =
        A.submatrix id (g ∘ e) := by ext; simp
    rw [eq]
    exact full_stack tu R old extra small _
  have t : (A.submatrix e.symm id).submatrix e id = A := by ext; simp
  change A.IsTotallyUnimodular
  rw [← t]
  exact hz.submatrix e id

end GroupOptimization.GeneralDeltaIP.Astra.Host
