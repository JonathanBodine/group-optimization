import GeneralDeltaIP.Paper2.CommonMatrix

/-! # The labelled quotient isomorphism and determinant certificate -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S2.Common

open Matrix Module Saturation Cap Binary GroupConstrainedIP

open Polyhedra GroupSFM GroupSFM.Machine
variable {n b : ℕ} {L R : Submodule ℚ (Fin n → ℚ)}
    {W U : Matrix (Fin b) (Fin n) ℤ}

theorem iso {A : Type} [AddCommGroup A]
    (w : ShortFlag.Equations L (L ⊔ R) W) (u : ShortFlag.Extends (L ⊓ R) R U)
    (g : (Fin b → ℤ) →ₗ[ℤ] A) (s : Function.Surjective g)
    (h : ∀ z, g z = 0 ↔ ∃ v, (W * Uᵀ) *ᵥ v = z) :
    ∃ e : G L R ≃+ A, ∀ y : integralPoints (L ⊔ R),
      e ((relations L R).mkQ y) = g (W *ᵥ y.val) := by
  let f := g.comp (W.mulVecLin.comp (integralPoints (L ⊔ R)).subtype)
  have sf : Function.Surjective f := by
    intro a
    obtain ⟨z,rfl⟩ := s a
    obtain ⟨y,hy,e⟩ := w.2.2.1 z
    exact ⟨⟨y,hy⟩,congrArg g e⟩
  have eq : relations L R = LinearMap.ker f := by
    ext y
    rw [matrix_ker w u,LinearMap.mem_ker]
    exact (h _).symm
  refine ⟨((Submodule.quotEquivOfEq _ _ eq).trans
      (f.quotKerEquivOfSurjective sf)).toAddEquiv,fun y ↦ ?_⟩
  change f.quotKerEquivOfSurjective sf
    (Submodule.quotEquivOfEq _ _ eq (Submodule.Quotient.mk y)) = f y
  rw [Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]

theorem nonsingular (M : Matrix (Fin b) (Fin b) ℤ)
    [Finite ((Fin b → ℤ) ⧸ LinearMap.range M.mulVecLin)] : M.det ≠ 0 := by
  let N := LinearMap.range M.mulVecLin
  let _ := Fintype.ofFinite ((Fin b → ℤ) ⧸ N)
  let c := Fintype.card ((Fin b → ℤ) ⧸ N)
  have lift (i : Fin b) : ∃ v, M *ᵥ v = c • (1 : Matrix (Fin b) (Fin b) ℤ) i := by
    change c • _ ∈ N
    rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,map_nsmul]
    exact card_nsmul_eq_zero
  choose V hv using lift
  have he : M * (of V)ᵀ = (c : ℤ) • (1 : Matrix (Fin b) (Fin b) ℤ) := by
    ext i j
    have t := congrFun (hv j) i
    rw [Matrix.mul_apply, Matrix.smul_apply]
    change (M *ᵥ V j) i = _
    rw [t, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Matrix.one_apply,Matrix.one_apply]
    simp only [eq_comm (a := j)]
  have cp : 0 < c := Fintype.card_pos
  have e := congrArg det he
  rw [det_mul,det_smul,det_one,mul_one] at e
  intro h
  rw [h,zero_mul] at e
  exact (ne_of_gt (by positivity : 0 < (c : ℤ) ^ Fintype.card (Fin b))) e.symm

theorem size (w : ShortFlag.Equations L (L ⊔ R) W)
    (u : ShortFlag.Extends (L ⊓ R) R U) :
    (W * Uᵀ).det ≠ 0 ∧ (W * Uᵀ).det.natAbs = index L R := by
  let N := LinearMap.range (W * Uᵀ).mulVecLin
  obtain ⟨e,_⟩ := iso w u N.mkQ N.mkQ_surjective fun z ↦ Submodule.Quotient.mk_eq_zero N
  have := (magnitudes L R).1
  have := Finite.of_surjective e e.surjective
  have ne := nonsingular (W * Uᵀ)
  exact ⟨ne,(latticeIndex b (W * Uᵀ) ne).2.symm.trans (Nat.card_congr e.symm.toEquiv)⟩

theorem decode (w : ShortFlag.Equations L (L ⊔ R) W)
    (u : ShortFlag.Extends (L ⊓ R) R U)
    {T : Labelling.{0} b} (t : Lattice.IsTable (W * Uᵀ) T) :
    Table L R W T :=
  ⟨t.1.trans (size w u).2,iso w u (IP.labelHom T.γ).toIntLinearMap t.2.2.1 t.2.2.2⟩

end GroupOptimization.GeneralDeltaIP.Paper.S2.Common
