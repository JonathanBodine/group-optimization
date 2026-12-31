import GeneralDeltaIP.Saturation.OddMinor

/-!
# A rational lift of a regular binary space

Select a rational row basis of the original totally unimodular witness.
A nonzero maximal minor of this basis must be a unit. Consequently its
rows already generate the saturated binary reduction, even when the
original witness had dependent rows (fact c9bda9ed600fb6d0).
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Matrix Submodule

variable {ι : Type} {r : ℕ}

/-- Select an integral presentation by retaining independent rows. -/
theorem Cap.exists_presentation_submatrix (T : Matrix (Fin r) ι ℤ) :
    ∃ (k : ℕ) (f : Fin k ↪ Fin r), Cap.Presents (T.submatrix f id) (Cap.rowSpace T) := by
  classical
  obtain ⟨κ, g, hg, hs, hi⟩ :=
    exists_linearIndependent' ℚ (T.map (Int.castRingHom ℚ)).row
  let _ : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, ⟨g ∘ e, hg.comp e.injective⟩, hi.comp e e.injective, ?_⟩
  change span ℚ (Set.range (((T.map (Int.castRingHom ℚ)).row ∘ g) ∘ e)) = _
  rw [e.surjective.range_comp]
  exact hs

namespace Binary

open Saturation

variable [Fintype ι]

/-- A TU witness itself gives the required lift, with the same labels. -/
theorem tu_lift {T : Matrix (Fin r) ι ℤ} (hT : T.IsTotallyUnimodular) :
    Cap.AtMost (Cap.rowSpace T) 1 ∧ modTwo (Cap.rowSpace T) = rowSpace T := by
  obtain ⟨k, f, hA⟩ := Cap.exists_presentation_submatrix T
  let A := T.submatrix f id
  have hle (I : Fin k → ι) : Cap.magnitude A I ≤ 1 := by
    obtain ⟨s, hs⟩ := (isTotallyUnimodular_iff_fintype _).mp
      (hT.submatrix f id) (Fin k) id I
    rw [Cap.magnitude, ← hs]
    cases s <;> decide
  refine ⟨⟨k, A, hA, fun I ↦ (Nat.div_le_self _ _).trans (hle I)⟩, ?_⟩
  obtain ⟨I, hi⟩ := hA.exists_ne_zero
  have hone : Cap.magnitude A I = 1 := le_antisymm (hle I) (Nat.pos_of_ne_zero hi)
  have hc : ¬ 2 ∣ Cap.content A := by
    intro hd
    have he := dvd_trans hd (Cap.content_dvd A I)
    rw [hone] at he
    exact (by decide : ¬ 2 ∣ (1 : ℕ)) he
  apply le_antisymm
  · rw [← rowSpace_eq_modTwo_of_odd_content hA hc]
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨f i, rfl⟩
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_modTwo.mpr ⟨T i, subset_span ⟨i, rfl⟩, rfl⟩

/-- Every regular binary space is a saturated reduction at cap one. -/
theorem Regular.exists_lift {U : Submodule (ZMod 2) (ι → ZMod 2)} (h : Regular U) :
    ∃ L : Submodule ℚ (ι → ℚ), Cap.AtMost L 1 ∧ modTwo L = U := by
  obtain ⟨_, T, hT, rfl⟩ := h
  exact ⟨Cap.rowSpace T, tu_lift hT⟩

end Binary

end GroupOptimization.GeneralDeltaIP
