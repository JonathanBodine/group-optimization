import Challenges.DeltaModularIP.Shared.Slices
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.BoundedLoops
import GroupOptimization.DeltaModularIP.Shared.Intersection.Integral
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix Module GroupSFM.Machine
open scoped Classical

variable {E K : Type} [Field K] [Fintype E] {n r s : ℕ}

open Shared
open Intersection Saturation in
theorem intersectionsAndSums_aux_index {J : Type} [Fintype J] [DecidableEq J]
    (V : RationalSpace E) (N : Submodule ℤ (E → ℤ)) (hN : N ≤ lattice V)
    (M : Matrix J E ℤ) (hm : Submodule.span ℤ (Set.range M.row) = N)
    (hi : LinearIndependent ℚ (overQ M).row) (hd : Fintype.card J = finrank ℚ V) :
    let t := N.toAddSubgroup.relIndex (lattice V).toAddSubgroup
    0 < t ∧ (∀ e : J → E, ((overQ M).submatrix id e).det ≠ 0 →
      (t : ℚ) ≤ |((overQ M).submatrix id e).det|) ∧
    ∃ e : J → E, |((overQ M).submatrix id e).det| = ((t * μ V : ℕ) : ℚ) := by
  intro t
  have hint : LinearIndependent ℤ M.row := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    have hh : ∑ i, (a i : ℚ) • (overQ M).row i = 0 := by
      ext i
      have h := congrFun ha i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
      change ∑ j, (a j : ℚ) * (M.row j i : ℚ) = 0
      exact_mod_cast h
    exact Int.cast_eq_zero.mp (Fintype.linearIndependent_iff.mp hi _ hh j)
  let b : Basis J ℤ N := (Basis.span hint).map (LinearEquiv.ofEq _ _ hm)
  have hb (j) : (b j).val = M.row j := by
    change (Basis.span hint j).val = _
    exact Basis.coe_span_apply _ _
  let c : Basis J ℤ (integralPoints V) := (finBasis ℤ (integralPoints V)).reindex
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_integralPoints, hd]))
  let u := fun j ↦ (⟨(b j).val, hN (b j).property⟩ : integralPoints V)
  have he : t = (c.toMatrix u).det.natAbs := by
    exact AddSubgroup.relIndex_eq_natAbs_det N.toAddSubgroup (lattice V).toAddSubgroup
      hN b c
  let C (e : J → E) := Matrix.of fun i j : J ↦ (c i).val (e j)
  have factor (e : J → E) : |((overQ M).submatrix id e).det| =
      ((t * (C e).det.natAbs : ℕ) : ℚ) := by
    have h : M.submatrix id e = (c.toMatrix u)ᵀ * C e := by
      ext i j
      have hs := congrArg (integralPoints V).subtype (c.sum_repr (u i))
      rw [map_sum] at hs
      simpa [Matrix.mul_apply, Basis.toMatrix_apply, C, Finset.sum_apply, u, hb]
        using (congrFun hs (e j)).symm
    change |((M.submatrix id e).map fun z ↦ (z : ℚ)).det| = _
    rw [← Int.cast_det, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast,
      h, det_mul, det_transpose, Int.natAbs_mul, he]
  obtain ⟨e, hdet⟩ :=
    (GroupConstrainedIP.MinorBounds.independent_iff_square (overQ M)ᵀ).mp hi
  rw [← transpose_submatrix, det_transpose] at hdet
  have pos (f : J → E) (hf : ((overQ M).submatrix id f).det ≠ 0) :
      0 < t ∧ 0 < (C f).det.natAbs := by
    have h := abs_pos.mpr hf
    rw [factor] at h
    have hp : 0 < t * (C f).det.natAbs := by exact_mod_cast h
    exact ⟨Nat.pos_of_mul_pos_right hp, Nat.pos_of_mul_pos_left hp⟩
  refine ⟨(pos e hdet).1, ?_, ?_⟩
  · intro f hf
    rw [factor]
    exact_mod_cast Nat.le_mul_of_pos_right t (pos f hf).2
  · obtain ⟨f, hf⟩ := attains c
    refine ⟨f, ?_⟩
    rw [factor, show (C f).det.natAbs = μ V from hf]

end GroupOptimization.DeltaModularIP
end
