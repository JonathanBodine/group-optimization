import GeneralDeltaChallenges.HeightTests
import GeneralDeltaIP.IntegralKernel.Results
import GeneralDeltaIP.Regularity.Lift
import GeneralDeltaIP.Complement.Basic
import GeneralDeltaIP.StackedBound.Pivot

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame

open Gain Matrix Terminals Module Cap Binary
open GroupConstrainedIP.MinorBounds

variable {n k q r : ℕ}

theorem realFull {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) : LinearIndependent ℝ (realMatrix A).row := by
  obtain ⟨I,hi⟩ := (independent_iff_square (overQ A)ᵀ).mp h
  refine (independent_iff_square (realMatrix A)ᵀ).mpr ⟨I,?_⟩
  rw [← transpose_submatrix,det_transpose] at hi ⊢
  change ((A.submatrix id I).map fun a ↦ (a : ℚ)).det ≠ 0 at hi
  change ((A.submatrix id I).map fun a ↦ (a : ℝ)).det ≠ 0
  rw [← Int.cast_det,Int.cast_ne_zero] at hi ⊢
  exact hi

theorem dualMatrix {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) :
    ∃ k, ∃ U : Matrix (Fin k) (Fin n) ℤ, Cap.rowSpace U = dual (Cap.rowSpace A) ∧
      ∀ x, realMatrix U *ᵥ x = 0 ↔ ∃ v, (realMatrix A)ᵀ *ᵥ v = x := by
  obtain ⟨U,hu⟩ := exists_presentation (dual (Cap.rowSpace A))
  have ha : Presents A (Cap.rowSpace A) := ⟨h,rfl⟩
  have eq : LinearMap.range (realMatrix A)ᵀ.mulVecLin =
      LinearMap.ker (realMatrix U).mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v,rfl⟩
      have orth : U * Aᵀ = 0 := by
        simpa using congrArg Matrix.transpose (ha.orthogonal hu)
      have orthR : realMatrix U * (realMatrix A)ᵀ = 0 := by
        rw [realMatrix,realMatrix, ← Matrix.transpose_map, ← Matrix.map_mul, orth]
        simp
      rw [LinearMap.mem_ker,mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,orthR,zero_mulVec]
    have rank := LinearMap.finrank_range_add_finrank_ker (realMatrix U).mulVecLin
    rw [← Matrix.rank,rank_eq_finrank_span_row,finrank_span_eq_card (realFull hu.1),
      finrank_pi,Fintype.card_fin,Fintype.card_fin] at rank
    rw [range_mulVecLin,col_transpose,finrank_span_eq_card (realFull h),Fintype.card_fin]
    have card := ha.complementary_ranks hu
    rw [Fintype.card_fin] at card
    omega
  refine ⟨_, U, hu.2, fun x ↦ ?_⟩
  change x ∈ LinearMap.ker (realMatrix U).mulVecLin ↔ x ∈ LinearMap.range (realMatrix A)ᵀ.mulVecLin
  rw [eq]

theorem roundImage {A : Matrix (Fin r) (Fin n) ℤ}
    (h : LinearIndependent ℚ (overQ A).row) (tu : A.IsTotallyUnimodular)
    (v : Fin r → ℝ) (l u : Fin n → ℤ)
    (bx : Inside (realGain l) (realGain u) ((realMatrix A)ᵀ *ᵥ v)) :
    ∃ y : Fin n → ℤ, (∀ i, l i ≤ y i ∧ y i ≤ u i) ∧
      ∃ w, (realMatrix A)ᵀ *ᵥ w = realGain y := by
  obtain ⟨k,U,eq,ker⟩ := dualMatrix h
  have fit : rho (Cap.rowSpace U) ≤ 1 := by
    rw [eq,rho_dual]
    exact rho_le_iff.mpr (Binary.tu_lift tu).1
  obtain ⟨y,hy,bounds⟩ := (integralKernel U).mpr fit _ ((ker _).mpr ⟨v,rfl⟩)
  refine ⟨y,fun i ↦ ⟨?_,?_⟩,(ker _).mp ?_⟩
  · exact (Int.le_floor.mpr (bx i).1).trans (bounds i).1
  · exact (bounds i).2.trans (Int.ceil_le.mpr (bx i).2)
  rw [real_image,hy]
  simp [realGain,funext_iff]

variable {F : Frame n}

theorem full (h : F.Valid q) : LinearIndependent ℚ (overQ (stack F.P F.M)).row := by
  have swap : (overQ (stack F.P F.M)).row ∘ finSumFinEquiv =
      ((overQ F.P).fromRows (overQ F.M)).row := by
    funext i j
    change ((stack F.P F.M).submatrix finSumFinEquiv id |>.map (Int.castRingHom ℚ)) i j = _
    rw [StackedBound.reindex]
    cases i <;> rfl
  rw [← linearIndependent_equiv finSumFinEquiv,swap]
  exact h.independent

theorem split (F : Frame n) (v : Fin (F.t + F.f) → ℝ) :
    (realMatrix (stack F.P F.M))ᵀ *ᵥ v =
      (realMatrix F.P)ᵀ *ᵥ (v ∘ Fin.castAdd F.f) +
      (realMatrix F.M)ᵀ *ᵥ (v ∘ Fin.natAdd F.t) := by
  funext i
  rw [mulVec,dotProduct,Fin.sum_univ_add]
  simp only [realMatrix,stack,transpose_apply,Matrix.map_apply,Matrix.of_apply,
    Pi.add_apply,mulVec,dotProduct,Function.comp_apply]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℤ ↦ (x : ℝ) * v (j.castAdd F.f))
      (congrFun (Fin.append_left F.P F.M j) i)
  exact Finset.sum_congr rfl fun j _ ↦ congrArg (fun x : ℤ ↦ (x : ℝ) * v (j.natAdd F.t))
    (congrFun (Fin.append_right F.P F.M j) i)

theorem join (F : Frame n) (a : Fin F.t → ℝ) (v : Fin F.f → ℝ) :
    (realMatrix (stack F.P F.M))ᵀ *ᵥ (Fin.append a v) =
      (realMatrix F.P)ᵀ *ᵥ a + (realMatrix F.M)ᵀ *ᵥ v := by
  rw [split, show Fin.append a v ∘ Fin.castAdd F.f = a from funext (Fin.append_left a v),
    show Fin.append a v ∘ Fin.natAdd F.t = v from funext (Fin.append_right a v)]

end GroupOptimization.GeneralDeltaIP.Terrain.HeightsFrame
