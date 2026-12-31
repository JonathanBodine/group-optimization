import GeneralDeltaIP.Lattice.Equations
import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.Classes

/-!
# Membership in the original image lattice

The only remaining obstruction after the equations is the class of `Lz`.
Paper II gives the index of a square lattice, expansion of additive maps in
coordinate labels, and the signed-adjugate integer decoder.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix Cap

variable {k m n : ℕ} {C : Matrix (Fin m) (Fin n) ℤ} {H : Matrix (Fin k) (Fin m) ℤ}

namespace Factorization

variable (F : Factorization C)

theorem residue_finite : Finite F.Residue :=
  (Polyhedra.latticeIndex n F.J F.nonsingular).1

theorem residue_card : Nat.card F.Residue = content Cᵀ :=
  (Polyhedra.latticeIndex n F.J F.nonsingular).2.trans F.det_eq_content

theorem groupMap_surjective : Function.Surjective F.groupMap := by
  intro y
  obtain ⟨w, hw⟩ := (LinearMap.range F.J.mulVecLin).mkQ_surjective y
  refine ⟨F.T *ᵥ w, ?_⟩
  rw [groupMap, LinearMap.comp_apply, mulVecLin_apply, mulVec_mulVec, F.leftInv, one_mulVec]
  exact hw

theorem groupMap_eq_zero_iff (z : Fin m → ℤ) :
    F.groupMap z = 0 ↔ ∃ v, F.J *ᵥ v = F.L *ᵥ z := by
  rw [groupMap, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  rfl

theorem groupMap_mulVec (v : Fin n → ℤ) : F.groupMap (C *ᵥ v) = 0 := by
  rw [F.groupMap_eq_zero_iff, mulVec_mulVec, ← F.recoverBasis]
  exact ⟨v, rfl⟩

/-- The gain on row label `i` is the class of column `i` of `L`. -/
def gains (i : Fin m) : F.Residue := (LinearMap.range F.J.mulVecLin).mkQ (F.L.col i)

theorem sum_gains (z : Fin m → ℤ) : (∑ i, z i • F.gains i) = F.groupMap z := by
  have h : F.gains = IP.coordinates F.groupMap.toAddMonoidHom := by
    ext i
    simp [gains, IP.coordinates, groupMap]
  rw [h]
  exact IP.evaluate_coordinates F.groupMap.toAddMonoidHom z

/-- Integer implementation of `J⁻¹ Lz`, exact on words passing the two tests. -/
def decode (z : Fin m → ℤ) : Fin n → ℤ := IP.Lattice.decode F.J (F.L *ᵥ z)

theorem decode_mulVec (v : Fin n → ℤ) : F.decode (C *ᵥ v) = v := by
  rw [decode, mulVec_mulVec, ← F.recoverBasis, IP.Lattice.decode_mul F.J F.nonsingular]

theorem decode_correct (hH : Presents H (equations C)) {z : Fin m → ℤ}
    (h : H *ᵥ z = 0) (hg : F.groupMap z = 0) : C *ᵥ F.decode z = z := by
  obtain ⟨v, hv⟩ := (F.groupMap_eq_zero_iff z).mp hg
  have he : C *ᵥ v = z := by
    calc
      C *ᵥ v = F.T *ᵥ (F.J *ᵥ v) := by rw [mulVec_mulVec, ← F.product]
      _ = z := by rw [hv, F.fixed_of_equations hH h]
  rw [← he, F.decode_mulVec]

theorem lift_iff (hH : Presents H (equations C)) (z : Fin m → ℤ) :
    (∃ v : Fin n → ℤ, C *ᵥ v = z) ↔ H *ᵥ z = 0 ∧ F.groupMap z = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨equations_mulVec hH v, F.groupMap_mulVec v⟩
  · exact fun ⟨h, hg⟩ ↦ ⟨_, F.decode_correct hH h hg⟩

theorem unique_lift_iff (hH : Presents H (equations C)) (z : Fin m → ℤ) :
    (∃! v : Fin n → ℤ, C *ᵥ v = z) ↔ H *ᵥ z = 0 ∧ F.groupMap z = 0 := by
  refine ⟨fun h ↦ (F.lift_iff hH z).mp h.exists, fun ⟨h, hg⟩ ↦ ?_⟩
  refine ⟨F.decode z, F.decode_correct hH h hg, fun v hv ↦ ?_⟩
  rw [← hv, F.decode_mulVec]

end Factorization

/-- The mathematical lattice step of the arbitrary-bound reduction. -/
theorem exactReduction : ExactReduction := by
  intro m n Δ C hr h
  obtain ⟨F⟩ := exists_factorization C hr
  obtain ⟨H, hH⟩ := exists_equations hr
  exact ⟨(presents_transpose C hr).content_pos, content_le hr h,
    F, H, F.det_eq_content, F.primitive, F.minor_le h, hH,
    hH.atMost_iff.mp (equations_atMost hr h), F.residue_finite, F.residue_card,
    F.unique_lift_iff hH⟩

end GroupOptimization.GeneralDeltaIP.Lattice
