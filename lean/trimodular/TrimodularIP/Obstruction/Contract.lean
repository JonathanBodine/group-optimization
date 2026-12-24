import TrimodularIP.Linkage.Dominant
import TrimodularIP.Linkage.Avoid

/-! # Coordinates after contracting a single recession ray (Claim 6.B)

To keep site indices fixed we replace discarded rows by copies of one
retained site. A basis adapted to the support of e induces a section, and
the difference from the identity is a multiple of e.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Obstruction

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r e u : Fin n → ℤ} {I J S T U : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {k : κ} {P Q : Form n}
  {h : LocalData D F γ I}

structure Contract (D : Matrix ι (Fin n) ℤ) (F : Matrix κ (Fin n) ℝ) (e : Fin n → ℤ)
    {s : ℕ} (B : Matrix (Fin n) (Fin s) ℤ) (A : Matrix (Fin s) (Fin n) ℤ)
    (σ : ι → ι) : Prop where
  rank : s < n
  kept : ∀ i, (D *ᵥ e) (σ i) = 0
  fixed : ∀ i, (D *ᵥ e) i = 0 → σ i = i
  identity : HasIdentityRows (D.submatrix σ id * B)
  bound : SquareMinorBound (stacked D F * realMat B) 1
  recover : ∀ r, A *ᵥ (B *ᵥ r) = r
  residual : ∀ r, ∃ t : ℤ, B *ᵥ (A *ᵥ r) = r + t • e
  zero : ∃ j, (D *ᵥ e) j = 1 ∧ ∀ t, (realMat D *ᵥ (realMat B *ᵥ t)) j = 0
  avoid : ∀ r, Disjoint (support (D *ᵥ r)) (support (D *ᵥ e)) → B *ᵥ (A *ᵥ r) = r

theorem choose_contract (h : MassRows D F γ) (he : PositionRay D e)
    (hi : (D *ᵥ e) i = 0) :
    ∃ (s : ℕ) (B : Matrix (Fin n) (Fin s) ℤ) (A : Matrix (Fin s) (Fin n) ℤ) (σ : ι → ι),
      Contract D F e B A σ := by
  obtain ⟨f,hf,hs⟩ := Face.adapted_rows h (support (D *ᵥ e))
  let C := D.submatrix f id
  let R := {j : Fin n // (D *ᵥ e) (f j) = 0}
  let g := (Fintype.equivFin R).symm
  let J := Subtype.val ∘ g
  let B := (C⁻¹).submatrix id J
  let A := D.submatrix (f ∘ J) id
  let σ (j) := if (D *ᵥ e) j = 0 then j else i
  have hJ : Injective J := Subtype.val_injective.comp g.injective
  have hrow (j : Fin n) (k : Fin (Fintype.card R)) :
      (D * B) (f j) k = if j = J k then 1 else 0 := by
    change (C * C⁻¹) j (J k) = _
    rw [Matrix.mul_nonsing_inv C hf,Matrix.one_apply]
  have hsec (x) (j : Fin n) (hj : (D *ᵥ e) (f j) = 0) :
      (D *ᵥ (B *ᵥ (A *ᵥ x))) (f j) = (D *ᵥ x) (f j) := by
    obtain ⟨l,hl⟩ := g.surjective (⟨j,hj⟩ : R)
    have hJl : J l = j := congrArg Subtype.val hl
    rw [← hJl,mulVec_mulVec]
    simp [mulVec,dotProduct,hrow,hJ.eq_iff,ite_mul,A]
  have hh : ∃ j, (D *ᵥ e) (f j) = 1 := by
    by_contra! hne
    have hz : C *ᵥ e = 0 := funext fun j ↦ (he.binary h.tu _).resolve_right (hne j)
    have : e = 0 := by
      simpa only [mulVec_mulVec,nonsing_inv_mul C hf,one_mulVec,mulVec_zero]
        using congrArg ((C⁻¹).mulVec) hz
    exact he.1.elementary.ne (by simp [this])
  obtain ⟨j,hj⟩ := hh
  refine ⟨_,B,A,σ,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have hlt := Fintype.card_lt_of_injective_not_surjective J hJ (by
      intro hs
      obtain ⟨l,rfl⟩ := hs j
      exact zero_ne_one ((g l).property.symm.trans hj))
    simpa using hlt
  · intro a
    unfold σ
    split <;> assumption
  · intro a ha
    simp [σ,ha]
  · intro l
    refine ⟨f (J l),fun x ↦ ?_⟩
    have hσ : σ (f (J l)) = f (J l) := by simp [σ,show (D *ᵥ e) (f (J l)) = 0 from (g l).property]
    have hv (k) : (D.submatrix σ id * B) (f (J l)) k = if l = k then 1 else 0 := by
      change (D * B) (σ (f (J l))) k = _
      simp only [hσ,hrow,hJ.eq_iff]
    simp [mulVec,dotProduct,realMat,hv,ite_mul]
  · have hC : SignedRows (stacked D F) (realMat C) :=
      fun a ↦ ⟨.inl (f a),1,abs_one,fun _ ↦ (one_mul _).symm⟩
    have hfull : FullMinorBound (stacked D F) 1 := h.rounding.minor
    have hb : |(realMat C).det| = 1 := det_unit_abs hf
    have hinv : realMat C⁻¹ * realMat C = 1 := by
      rw [← realMat_product,nonsing_inv_mul _ hf]
      ext i j; simp [realMat,Matrix.one_apply]
    have hb' := hfull.tableau (by norm_num) (abs_pos.mp (hb.trans_gt zero_lt_one)) hC
      (S := stacked D F * realMat C⁻¹) (by
        rw [Matrix.mul_assoc,hinv,Matrix.mul_one]; exact SignedRows.refl _)
    rw [hb,div_one] at hb'
    intro k I K
    exact hb' k I (J ∘ K)
  · intro r
    change D.submatrix (f ∘ J) id *ᵥ (B *ᵥ r) = _
    ext l
    change (D *ᵥ (B *ᵥ r)) (f (J l)) = _
    rw [mulVec_mulVec]
    simp [mulVec,dotProduct,hrow,hJ.eq_iff,ite_mul]
  · intro r
    let w := B *ᵥ (A *ᵥ r) - r
    have hp := pivot_ray h he (i := f j) (by rw [position_apply,← realVec_mulVec];simp [hj])
    have ha : support (realMat D *ᵥ realVec w) ⊆ support (D *ᵥ e) := by
      refine hs _ ⟨_,rfl⟩ fun l hl ↦ ?_
      rw [← realVec_mulVec,realVec_apply,Int.cast_eq_zero]
      unfold w
      rw [mulVec_sub,Pi.sub_apply,hsec r l (not_ne_iff.mp hl),sub_self]
    have heq := hp.eq (y := realVec w) (fun l hl ↦ by
      rw [position_apply,← realVec_mulVec,realVec_apply,Int.cast_eq_zero] at hl
      exact not_ne_iff.mp fun hn ↦ ha hn hl)
    refine ⟨(D *ᵥ w) (f j),?_⟩
    rw [add_comm,← sub_eq_iff_eq_add]
    apply realVec_injective
    rw [position_apply,← realVec_mulVec,realVec_apply] at heq
    exact heq.trans (by ext; simp)
  · refine ⟨f j,hj,fun t ↦ ?_⟩
    rw [mulVec_mulVec,← realMat_product]
    have hne (k) : j ≠ J k := fun he ↦ (show (D *ᵥ e) (f j) ≠ 0 by omega) (he.symm ▸ (g k).property)
    simp [mulVec,dotProduct,realMat,hrow,hne]
  · intro r hr
    have hv : C *ᵥ (B *ᵥ (A *ᵥ r)) = C *ᵥ r := by
      ext l
      by_cases hl : (D *ᵥ e) (f l) = 0
      · exact hsec _ _ hl
      have ho : (D *ᵥ r) (f l) = 0 := not_ne_iff.mp (fun hn ↦ Set.disjoint_left.mp hr hn hl)
      change (D *ᵥ (B *ᵥ (A *ᵥ r))) (f l) = (D *ᵥ r) (f l)
      rw [ho,mulVec_mulVec]
      have hne (k) : l ≠ J k := fun he ↦ hl (he.symm ▸ (g k).property)
      simp [mulVec,dotProduct,hrow,hne]

    have hleft : LeftInverse ((C⁻¹).mulVec) C.mulVec := by
      intro x
      rw [mulVec_mulVec,nonsing_inv_mul C hf,one_mulVec]
    exact hleft.injective hv

end GroupOptimization.TrimodularIP.Obstruction
