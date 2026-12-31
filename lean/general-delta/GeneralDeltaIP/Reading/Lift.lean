import GeneralDeltaIP.Reading.Data
import GroupOptimization.GroupConstrainedIP.Lemmas.CircuitRows

/-!
# Lifting through the pivot

The equations first put the word in the rational column space of the
original matrix. On that space the selected entries determine the whole
word. The numbered table certifies integrality of their inverse image.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Pivot.Data

open Matrix GroupSFM Polyhedra GroupConstrainedIP GroupOptimization.GeneralDeltaIP.Lattice

variable {I : Instance} {Δ : ℕ} (F : Data I) {R : Labelling.{0} I.n}

theorem decode_mulVec (hF : F.Valid Δ) (v : Fin I.n → ℤ) :
    F.decode (I.A *ᵥ v) = v := by
  rw [decode, mulVec_mulVec, ← hF.product, IP.Lattice.decode_mul F.B hF.nonsingular]

theorem lift (hF : F.Valid Δ) {z : Fin I.m → ℤ} {v : Fin I.n → ℤ}
    (hz : F.H *ᵥ z = 0) (hv : F.B *ᵥ v = F.P *ᵥ z) : I.A *ᵥ v = z := by
  obtain ⟨x, hx⟩ := (equations_iff (C := I.A) hF.presentation z).mp hz
  change overQ I.A *ᵥ x = intVec ℚ z at hx
  have hp : overQ F.B = overQ F.P * overQ I.A := by
    rw [hF.product, overQ, overQ, overQ, ← Matrix.map_mul]
  have hd : (overQ F.B).det ≠ 0 := by
    rw [← IP.Lattice.Inverse.detCast]
    exact_mod_cast hF.nonsingular
  have he : intVec ℚ v = x := by
    apply mulVec_injective_of_det_ne_zero hd
    rw [CircuitRows.product, hv, ← CircuitRows.product, hp, ← mulVec_mulVec, hx]
  have hu : intVec ℚ (I.A *ᵥ v) = intVec ℚ z := by
    rw [← CircuitRows.product, he, hx]
  exact funext fun i ↦ Int.cast_injective (α := ℚ) (congrFun hu i)

theorem unique_lift_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (z : Fin I.m → ℤ) :
    (∃! v : Fin I.n → ℤ, I.A *ᵥ v = z) ↔
      F.H *ᵥ z = 0 ∧ IP.evaluate R.γ (F.P *ᵥ z) = 0 := by
  rw [hR.2.2.2]
  constructor
  · rintro ⟨v, rfl, _⟩
    exact ⟨equations_mulVec (C := I.A) hF.presentation v, v, by rw [mulVec_mulVec, hF.product]⟩
  · rintro ⟨hz, v, hv⟩
    refine ⟨v, F.lift hF hz hv, fun w hw ↦ ?_⟩
    rw [← F.decode_mulVec hF w, hw, ← F.lift hF hz hv, F.decode_mulVec hF]

theorem evaluate_shifted (R : Labelling.{0} I.n) (ℓ x : Fin I.m → ℤ) :
    IP.evaluate (F.shifted R ℓ).γ x = IP.evaluate R.γ (F.P *ᵥ x) := by
  let φ := (IP.labelHom R.γ).comp F.P.mulVecLin.toAddMonoidHom
  have he : (F.shifted R ℓ).γ = IP.coordinates φ := by
    funext i
    simp [φ, shifted, IP.coordinates]
    rfl
  rw [he]
  exact IP.evaluate_coordinates φ x

theorem shifted_lift_iff (hF : F.Valid Δ) (hR : IsTable F.B R) (ℓ x : Fin I.m → ℤ) :
    (∃! v : Fin I.n → ℤ, I.A *ᵥ v = ℓ + x) ↔
      F.H *ᵥ x = -(F.H *ᵥ ℓ) ∧ IP.evaluate (F.shifted R ℓ).γ x = (F.shifted R ℓ).r := by
  rw [F.unique_lift_iff hF hR, F.evaluate_shifted, add_comm ℓ, mulVec_add, mulVec_add,
    eq_neg_iff_add_eq_zero]
  change _ ∧ IP.labelHom R.γ _ = 0 ↔ _ ∧ IP.labelHom R.γ _ = IP.labelHom R.γ (-(F.P *ᵥ ℓ))
  rw [map_add, map_neg, eq_neg_iff_add_eq_zero]

end GroupOptimization.GeneralDeltaIP.Pivot.Data
