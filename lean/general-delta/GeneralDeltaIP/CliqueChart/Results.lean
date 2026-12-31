import GeneralDeltaChallenges.CliquePattern
import GeneralDeltaIP.OddChart.Basic
import GeneralDeltaIP.Saturation.Chart
import GeneralDeltaIP.Display.Ratios

/-! # Normalized rational charts with bounded minors

The prescribed binary basis gives a rational identity block and odd
lifts for its rows. Complete a nonzero minor to a full minor using
this identity block, then compare it to the unit minor.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Cap Saturation

private theorem from_ratio {D : ℕ} {x : ℚ} (h : |x| ∈ Display.ratio D) :
    x ∈ palette D := by
  obtain ⟨a,b,_,ha,hb,hd,eq⟩ := h
  rcases le_total 0 x with pos|neg
  · rw [abs_of_nonneg pos] at eq
    refine mem_image.mpr ⟨((a : ℤ),b),mem_product.mpr
      ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,mem_Icc.mpr ⟨hb,hd⟩⟩,?_⟩
    simpa using eq.symm
  rw [abs_of_nonpos neg] at eq
  refine mem_image.mpr ⟨((-(a : ℤ)),b),mem_product.mpr
    ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,mem_Icc.mpr ⟨hb,hd⟩⟩,?_⟩
  simp [neg_div,← eq]

private theorem bounded {ι : Type} [Fintype ι] {D r : ℕ} {A : Matrix (Fin r) ι ℚ}
    {J : Fin r → ι} (pivot : A.submatrix id J = 1) (bound : AtMost (Display.space A) D) :
    InPalette (palette D) A := by
  intro γ _ _ i j
  by_cases hz : (A.submatrix i j).det = 0
  · rw [hz]
    exact mem_image.mpr ⟨(0,1),by simp; exact bound.pos,by simp⟩
  have inj : Function.Injective i := by
    intro x y he
    by_contra ne
    exact hz (det_zero_of_row_eq ne (by ext; simp [he]))
  let e := (Fintype.equivFin γ).symm
  obtain ⟨I,hI⟩ := exists_full_minor_eq_of_identity pivot (i ∘ e) (j ∘ e)
    (inj.comp e.injective)
  have one : 1 ∈ Schur.magnitudes A := ⟨one_ne_zero,J,by rw [pivot,det_one,abs_one]⟩
  refine from_ratio (Display.magnitudes_subset_ratio one bound
    ⟨abs_ne_zero.mpr hz,I,congrArg abs ?_⟩)
  exact hI.trans (det_submatrix_equiv_self e (A.submatrix i j))

theorem rationalChart : RationalChart := by
  intro ι _ L D r cap J dim onto
  obtain ⟨A,pivot,space,rows,_⟩ := OddChart.atBasis L dim J onto
  refine ⟨A,bounded pivot (rho_le_iff.mp (by rwa [space])),?_⟩
  intro i
  obtain ⟨x,hx,⟨b,hb,z,eq,red⟩,unit⟩ := rows i
  exact ⟨x,hx,unit,fun e ↦ ⟨z e,b,hb,red e,eq e⟩⟩

end GroupOptimization.GeneralDeltaIP.Clique
