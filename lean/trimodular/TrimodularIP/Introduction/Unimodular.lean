import TrimodularIP.Algorithm.Lattice
import GroupOptimization.LP.RationalPolyhedra
import GroupOptimization.GroupConstrainedIP.Lemmas.RoundingDisplacements
import Mathlib.Order.Preorder.Finite

/-!
# The unimodular case in the introduction

A minimal face need not be a vertex. We choose a basis of the column space
of A before choosing tight rows. This keeps the determinant of the square
system a rank-order minor of the original matrix, even at rank zero.
-/

namespace GroupOptimization.TrimodularIP.Introduction

open Matrix IP Polyhedra Circuits GroupConstrainedIP

variable {m n r : ℕ} {A : Mat ℤ m n} {b : Vec ℤ m} {F : Set (Vec ℝ n)}

/-- On a nonempty affine section contained in the polyhedron, any direction
preserving the selected equations belongs to the lineality space. -/
theorem section_kernel {M : Mat ℝ m n} {c : Vec ℝ m} {s : Finset (Fin m)}
    (hne : (equations M c s).Nonempty) (hs : equations M c s ⊆ feasible M c) :
    tangent M s = lineality M := by
  obtain ⟨x,hx⟩ := hne
  refine le_antisymm (fun d hd ↦ ?_) (lineality_le_tangent _ _)
  have hall (t : ℝ) : M *ᵥ (x + t • d) ≤ c := by
    apply hs
    intro i hi
    rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
      mem_tangent.mp hd i hi, smul_zero, add_zero]
    exact hx i hi
  change M *ᵥ d = 0
  ext i
  by_contra h
  change (M *ᵥ d) i ≠ 0 at h
  have hle := hall ((c i + 1 - (M *ᵥ x) i) / (M *ᵥ d) i) i
  rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, div_mul_cancel₀ _ h] at hle
  linarith

/-- Cramer's rule on a nonsingular rank-order submatrix for Δ = 1. -/
theorem unit_minor_integral (h : RankMinors A 1) (hr : r = (overQ A).rank)
    (I : Fin r → Fin m) (J : Fin r → Fin n)
    (hd : (realMat (A.submatrix I J)).det ≠ 0)
    {x : Vec ℝ r} {u : Vec ℤ r} (hx : realMat (A.submatrix I J) *ᵥ x = realVec u) :
    ∃ z : Vec ℤ r, realVec z = x := by
  let B := A.submatrix I J
  have hB : B.det ≠ 0 := by
    rw [realMat_det] at hd
    exact_mod_cast hd
  have hb : B.det.natAbs ≤ 1 := h _ hr I J
  have he : |B.det| = 1 := by
    rw [← Int.natCast_natAbs]
    omega
  obtain ⟨C, _, hc⟩ := scaledInverse hB he
  change realMat B *ᵥ x = realVec u at hx
  refine ⟨C *ᵥ u, ?_⟩
  rw [realVec_mulVec, hc, ← hx, Int.cast_one, one_smul, mulVec_mulVec,
    nonsing_inv_mul _ (det_isUnit hB), one_mulVec]

/-- Introduction, lines 11–15. All rank orders and both empty dimensions
are allowed. The point is in the given minimal face, without a pointedness
or full-column-rank assumption. -/
theorem minimalFace_integral (h : RankMinors A 1)
    (hf : MinimalFace (feasible (realMat A) (realVec b)) F) :
    ∃ z : Vec ℤ n, realVec z ∈ F := by
  obtain ⟨hne,hs,s,rfl⟩ := (minimalFace_iff_equations _).mp hf
  obtain ⟨r,J,hr,hj,hcols⟩ := Distance.column_basis (realMat A)
  have hr' : r = (overQ A).rank := hr.trans (Distance.columns_rank A)
  let M := (realMat A).submatrix id J
  have hk := section_kernel hne hs
  have hi : LinearIndependent ℝ (M.submatrix ((↑) : s → Fin m) id).col := by
    rw [← mulVec_injective_iff]
    change Function.Injective (M.submatrix ((↑) : s → Fin m) id).mulVecLin
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr (fun d hd ↦ ?_)
    have hmem : M *ᵥ d ∈ LinearMap.range (realMat A).mulVecLin := by
      rw [← hcols]
      exact ⟨d, rfl⟩
    obtain ⟨v,hv⟩ := hmem
    change realMat A *ᵥ v = M *ᵥ d at hv
    have ht : v ∈ tangent (realMat A) s := by
      apply mem_tangent.mpr
      intro i hi
      rw [hv]
      exact congrFun (show M.submatrix ((↑) : s → Fin m) id *ᵥ d = 0 from hd) ⟨i,hi⟩
    rw [hk] at ht
    change d = 0
    apply (mulVec_injective_iff.mpr hj)
    change M *ᵥ d = M *ᵥ 0
    rw [← hv, mulVec_zero]
    exact ht
  obtain ⟨f,hf⟩ := (MinorBounds.independent_iff_square _).mp hi
  let I : Fin r → Fin m := fun i ↦ f i
  obtain ⟨x,hx⟩ := hne
  have hmem : realMat A *ᵥ x ∈ LinearMap.range M.mulVecLin := by
    rw [show LinearMap.range M.mulVecLin = _ from hcols]
    exact ⟨x, rfl⟩
  obtain ⟨y,hy⟩ := hmem
  change M *ᵥ y = realMat A *ᵥ x at hy
  have hsys : realMat (A.submatrix I J) *ᵥ y = realVec (b ∘ I) := by
    ext i
    exact (congrFun hy (I i)).trans (hx _ (f i).property)
  obtain ⟨z,hz⟩ := unit_minor_integral h hr' I J hf hsys
  let E := (1 : Mat ℤ n n).submatrix id J
  have he : A * E = A.submatrix id J := mul_submatrix_one (Equiv.refl _) J A
  refine ⟨E *ᵥ z, ?_⟩
  have hact : realMat A *ᵥ realVec (E *ᵥ z) = realMat A *ᵥ x := by
    rw [← realVec_mulVec, mulVec_mulVec, he, realVec_mulVec, hz]
    exact hy
  intro i hi
  rw [hact]
  exact hx i hi

/-- Every nonempty face contains a minimal one. In particular any
nonempty optimal face also has an integral optimizer. -/
theorem face_integral (h : RankMinors A 1)
    (hf : Face (feasible (realMat A) (realVec b)) F) :
    ∃ z : Vec ℤ n, realVec z ∈ F := by
  let P := feasible (realMat A) (realVec b)
  let C := {G | Face P G ∧ G ⊆ F}
  have hfin : C.Finite := (finite_faces _ _).subset (fun _ hg ↦ hg.1)
  obtain ⟨G,hg⟩ := hfin.exists_minimal (show C.Nonempty from ⟨F,hf,Set.Subset.rfl⟩)
  have hmin : MinimalFace P G := by
    refine ⟨hg.1.1, fun H hh hsub ↦ Set.Subset.antisymm hsub ?_⟩
    exact hg.2 ⟨hh,hsub.trans hg.1.2⟩ hsub
  obtain ⟨z,hz⟩ := minimalFace_integral h hmin
  exact ⟨z,hg.1.2 hz⟩

end GroupOptimization.TrimodularIP.Introduction
