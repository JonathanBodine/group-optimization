import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# A primitive integral row as the first coordinate

The Bézout functional splits the lattice into the prescribed row and
its complementary kernel. Coordinates of the standard rows in this
basis give the integral inverse matrix.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Flat

open Matrix Module

variable {n : ℕ}

private theorem first_basis (a b : Fin (n+1) → ℤ) (h : b ⬝ᵥ a = 1) :
    ∃ B : Basis (Fin (n+1)) ℤ (Fin (n+1) → ℤ), B 0 = a := by
  let f : (Fin (n+1) → ℤ) →ₗ[ℤ] ℤ :=
    { toFun := fun x ↦ b ⬝ᵥ x
      map_add' := fun x y ↦ dotProduct_add _ _ _
      map_smul' := fun t x ↦ dotProduct_smul _ _ _ }
  let K := LinearMap.ker f
  let g := (LinearMap.toSpanSingleton ℤ _ a).coprod K.subtype
  have fa : f a = 1 := h
  have hg : Function.Bijective g := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨t, x⟩ hx
      change t • a + x.val = 0 at hx
      have ht := congrArg f hx
      rw [map_add, map_smul, fa, show f x.val = 0 from x.property, map_zero, add_zero,
        smul_eq_mul, mul_one] at ht
      subst t
      rw [zero_smul, zero_add] at hx
      exact Prod.ext rfl (Subtype.ext hx)
    · intro x
      have hx : x - f x • a ∈ K := by
        change f (x - f x • a) = 0
        rw [map_sub, map_smul, fa, smul_eq_mul, mul_one, sub_self]
      exact ⟨(f x, ⟨_, hx⟩), add_sub_cancel _ _⟩
  let B := ((Basis.singleton Unit ℤ).prod (finBasis ℤ K)).map (LinearEquiv.ofBijective g hg)
  let e := B.indexEquiv (Pi.basisFun ℤ _)
  let e' := e.trans (Equiv.swap (e (.inl ())) 0)
  have e0 : e'.symm 0 = .inl () := e'.symm_apply_eq.mpr (by simp [e'])
  refine ⟨B.reindex e', ?_⟩
  rw [Basis.reindex_apply, e0]
  simp [B, Basis.prod_apply, g]

theorem primitive_matrix (a b : Fin (n+1) → ℤ) (h : b ⬝ᵥ a = 1) :
    ∃ U V : Matrix (Fin (n+1)) (Fin (n+1)) ℤ,
      U * V = 1 ∧ V * U = 1 ∧ U.row 0 = a := by
  obtain ⟨B, hB⟩ := first_basis a b h
  let U := Matrix.of fun i j ↦ B i j
  let V := Matrix.of fun i j ↦ B.repr ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i) j
  have vu : V * U = 1 := by
    ext i j
    have eq := congrFun (B.sum_repr ((1 : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) i)) j
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, V, U,
      Matrix.of_apply] using eq
  exact ⟨U, V, mul_eq_one_comm.mp vu, vu, hB⟩

end GroupOptimization.GeneralDeltaIP.Gain.Flat
