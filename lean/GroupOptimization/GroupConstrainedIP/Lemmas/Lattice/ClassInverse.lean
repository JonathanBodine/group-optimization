import GroupOptimization.GroupConstrainedIP.Lemmas.Lattice.Classes

noncomputable section

/-!
# Displayed integer inverses

For a nonsingular integral matrix B, the common denominator is the
absolute determinant. The sign-corrected adjugate is obtained by
multiplying the rational inverse by that denominator. Neither the
determinant nor the entries are ever used as loop indices unless an
explicit bound is also available.
-/

namespace GroupOptimization

open Polyhedra IP.Lattice Matrix LP

namespace IP.Lattice.Inverse

variable {n : ℕ} {B : Mat ℤ n n} (D : Inverse B)

theorem detCast : (B.det : ℚ) = (overQ B).det := by
  exact (Int.castRingHom ℚ).map_det B

theorem den_cast : (D.den : ℚ) = |(overQ B).det| := by
  rw [D.den_eq, ← detCast]
  simp

include D in
theorem rational_ne : (overQ B).det ≠ 0 := by
  rw [← detCast, ne_eq, Int.cast_eq_zero]
  exact D.det_ne

theorem num_cast : overQ D.num = (D.den : ℚ) • (overQ B)⁻¹ := by
  have h : overQ D.num * overQ B = (D.den : ℚ) • (1 : Mat ℚ n n) := by
    rw [overQ, overQ, ← Matrix.map_mul, D.num_eq, numerator_mul, ← D.den_eq]
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split <;> simp
  conv => lhs; rw [← Matrix.mul_one (overQ D.num), ← mul_nonsing_inv (overQ B)
    (isUnit_iff_ne_zero.mpr D.rational_ne)]
  rw [← Matrix.mul_assoc, h, smul_mul_assoc, Matrix.one_mul]

end IP.Lattice.Inverse

namespace GroupSFM.Machine

/-- The matrix is supplied separately. Both entries in this pair are
computed by exact rational arithmetic even when the inputs are large. -/
def Value.inverseZ {n : ℕ} {B : Mat ℤ n n} (D : Inverse B) :=
  pair (.rat D.den) (.mat (overQ D.num))

namespace Run

variable {Ω : Type*} {E : Env Ω} {n p r : Ω → ℕ} {x : Ω → ℚ}
  {A : ∀ u, Mat ℚ (p u) (n u)} {C : ∀ u, Mat ℚ (n u) (r u)}
  {B : ∀ u, Mat ℤ (n u) (n u)}

theorem matrixScale (ha : SP E (fun u ↦ .mat (A u))) (hx : SP E (fun u ↦ .rat (x u))) :
    SP E (fun u ↦ .mat (x u • A u)) := by
  refine ha.len.vec fun D l hi ↦ ?_
  have hr := (ha.pull l).line hi
  refine hr.len.vector fun F k hj ↦ ?_
  exact (hx.pull (k.trans l)).mulQ ((hr.pull k).entry hj)

theorem integerInverse (hb : SP E (fun u ↦ .mat (overQ (B u))))
    (D : ∀ u, Inverse (B u)) : SP E (fun u ↦ .inverseZ (D u)) := by
  have hd := hb.determinant.absQ
  have hx := hb.invertQ fun u ↦ (D u).rational_ne
  exact (hd.both (hx.matrixScale hd)).congr fun u ↦ by
    rw [Value.inverseZ, (D u).num_cast, (D u).den_cast]

/-- Convert a rational register with a known natural value and a
charged upper bound to the corresponding unary index by comparison. -/
theorem boundedIndex (hn : SP E (fun u ↦ .rat (n u)))
    (hp : SP E (fun u ↦ .idx (p u))) (h : ∀ u, n u ≤ p u) :
    SP E (fun u ↦ .idx (n u)) := by
  have hi : SP E (fun u ↦ .idx (∑ i : Fin (p u + 1), if i.val = n u then i.val else 0)) := by
    refine (hp.add (one E)).sumIdx fun D l hj ↦ ?_
    have he := (hj.castQ.eqQ (hn.pull l)).iff
      (B := fun i ↦ i.2.val = n i.1) fun _ ↦ Nat.cast_inj
    exact (he.ite hj (zero D)).congr fun _ ↦ by split <;> rfl
  refine hi.congr fun u ↦ ?_
  let i : Fin (p u + 1) := ⟨n u, Nat.lt_succ_of_le (h u)⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [i]
  · intro j _ hj
    exact ite_eq_right (fun he ↦ hj (Fin.ext he))

end Run
end GroupSFM.Machine
end GroupOptimization
