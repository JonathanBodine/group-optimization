import GeneralDeltaIP.Lattice.Basis
import Mathlib.Algebra.Field.ZMod

/-!
# Primitive columns and maximal minors

An integral left inverse survives reduction modulo every prime. A nonsingular
minor in each such field rules out any prime in the content. This also gives
the minor selection needed for the Bézout construction.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix Cap GroupConstrainedIP.MinorBounds

variable {m n Δ : ℕ} {C T : Matrix (Fin m) (Fin n) ℤ} {L : Matrix (Fin n) (Fin m) ℤ}

theorem magnitude_transpose (C : Matrix (Fin m) (Fin n) ℤ) (I : Fin n → Fin m) :
    magnitude Cᵀ I = (C.submatrix I id).det.natAbs := by
  rw [magnitude, ← transpose_submatrix, det_transpose]

/-- A split injection retains column independence over every field. -/
theorem independent_of_leftInv (h : L * T = 1) (K : Type) [Field K] :
    LinearIndependent K (T.map (Int.castRingHom K)).col := by
  have he : L.map (Int.castRingHom K) * T.map (Int.castRingHom K) = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one] <;> simp
  apply mulVec_injective_iff.mp
  intro x y hxy
  have := congrArg (fun v ↦ L.map (Int.castRingHom K) *ᵥ v) hxy
  simpa only [mulVec_mulVec, he, one_mulVec] using this

theorem exists_prime_minor (h : L * T = 1) {p : ℕ} (hp : p.Prime) :
    ∃ I : Fin n → Fin m, ¬ p ∣ (T.submatrix I id).det.natAbs := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨I, hI⟩ := (independent_iff_square _).mp (independent_of_leftInv h (ZMod p))
  have hn : ((T.submatrix I id).det : ZMod p) ≠ 0 := by
    rw [Int.cast_det]
    exact hI
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast] at hn
  exact ⟨I, hn⟩

theorem content_of_leftInv (h : L * T = 1) : content Tᵀ = 1 := by
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  obtain ⟨I, hI⟩ := exists_prime_minor h hp
  exact hI (hd.trans (by rw [← magnitude_transpose]; exact content_dvd _ _))

theorem content_le (hr : (C.map (Int.castRingHom ℚ)).rank = n)
    (h : ∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ) :
    content Cᵀ ≤ Δ := by
  obtain ⟨I, hI⟩ := (presents_transpose C hr).exists_ne_zero
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hI) (content_dvd Cᵀ I)).trans
    ((magnitude_transpose C I).trans_le (h I))

namespace Factorization

variable (F : Factorization C)

theorem primitive : content F.Tᵀ = 1 := content_of_leftInv F.leftInv

theorem magnitude_eq (I : Fin n → Fin m) :
    magnitude Cᵀ I = F.J.det.natAbs * magnitude F.Tᵀ I := by
  rw [magnitude_transpose, magnitude_transpose, det_product_minor F.product,
    Int.natAbs_mul, mul_comm]

theorem det_eq_content : F.J.det.natAbs = content Cᵀ := by
  rw [content, funext F.magnitude_eq, Finset.gcd_mul_left, normalize_eq,
    ← content, F.primitive, mul_one]

theorem minor_eq (I : Fin n → Fin m) :
    (F.T.submatrix I id).det.natAbs = normalized Cᵀ I := by
  rw [← magnitude_transpose, normalized, F.magnitude_eq, ← F.det_eq_content,
    Nat.mul_div_cancel_left _ (Int.natAbs_pos.mpr F.nonsingular)]

theorem minor_le (h : ∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ)
    (I : Fin n → Fin m) : (F.T.submatrix I id).det.natAbs ≤ Δ / content Cᵀ := by
  rw [F.minor_eq, normalized, magnitude_transpose]
  exact Nat.div_le_div_right (h I)

end Factorization

end GroupOptimization.GeneralDeltaIP.Lattice
