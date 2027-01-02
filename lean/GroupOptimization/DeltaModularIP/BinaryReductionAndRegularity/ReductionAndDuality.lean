import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Matrix Function GroupSFM.Machine
open scoped Classical
open GroupOptimization.DeltaModularIP renaming pin → pinned
open BinaryReduction

variable {E : Type} [Fintype E]

open Shared

/-- Theorem 5.3 (Reduction and duality). Every lattice row basis reduces to a binary
basis of the same dimension. Reduction commutes with duality, μ and spread are
unchanged, and zero spread (in particular μ = 1) implies regularity. -/
theorem reductionAndDuality (L : RationalSpace E) :
    (∀ {r : ℕ} (M : Matrix (Fin r) E ℤ), LatticeBasis Mᵀ L → Lift 2 Mᵀ (bin L)) ∧
    finrank (ZMod 2) (bin L) = finrank ℚ L ∧ bin (dual L) = dual (bin L) ∧
    μ (dual L) = μ L ∧ spread (dual L) = spread L ∧
    (spread L = 0 → Regular (bin L)) ∧ (μ L = 1 → spread L = 0 ∧ Regular (bin L)) := by
  have spec := (duality L).1
  obtain ⟨_, _, ratio, _, red⟩ := latticeBasesAndDuality L
  have dim := ((projectionsSectionsAndReduction.1 L ∅).2.2.2 2).1
  refine ⟨?_, dim, red, ratio, congrArg (fun s ↦ sSup (padicValNat 2 '' s)) spec,
    ?_, fun h ↦ ⟨?_, Saturation.regular_modTwo_of_atMost_one (μ_le_iff.mp h.le)⟩⟩
  · intro r M h
    let b : Basis (Fin r) ℤ (Saturation.integralPoints L) :=
      (Basis.span h.1).map (LinearEquiv.ofEq _ _ h.2)
    have eq : (Mᵀ.map (Int.castRingHom (ZMod 2))).col =
        (Saturation.modTwo L).subtype ∘ Saturation.binaryBasis b := by
      funext i j
      rw [Function.comp_apply, Saturation.binaryBasis_apply]
      change _ = ((b i).val j : ZMod 2)
      have bi : (b i).val = Mᵀ.col i := by
        simp only [b, Basis.map_apply]
        exact Basis.coe_span_apply h.1 i
      rw [bi]
      rfl
    unfold BinaryReduction.Lift
    dsimp only
    rw [eq]
    refine ⟨(Saturation.binaryBasis b).linearIndependent.map' _
      (LinearMap.ker_eq_bot.mpr (Saturation.modTwo L).subtype_injective), ?_⟩
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_subtype_top]
    rfl
  · intro zero
    obtain ⟨r, A, hA, hc⟩ := Saturation.exists_presentation_odd_content L
    obtain ⟨I, hI⟩ := Saturation.exists_odd_minor (Saturation.binary_independent_of_odd_content hc)
    rw [regular_iff, bin_eq, ← Saturation.rowSpace_eq_modTwo_of_odd_content hA hc]
    apply Triangular.regular_of_four_dvd hI
    intro J hd
    by_cases hz : (A.submatrix id J).det = 0
    · rw [hz]
      exact dvd_zero _
    have nz := (Cap.normalized_ne_zero_iff A J).mpr (Int.natAbs_ne_zero.mpr hz)
    have mem : Cap.normalized A J ∈ Cap.spectrum L := hA.spectrum_eq.symm ▸ ⟨nz, J, rfl⟩
    have bound : multiplicity 2 (Cap.normalized A J) ≤ spread L :=
      le_csSup ((Cap.spectrum_finite L).image (padicValNat 2)).bddAbove
        ⟨_, mem, Nat.padicValNat_def⟩
    have dvd : 2 ^ 1 ∣ Cap.magnitude A J := by
      simpa [Cap.magnitude] using Int.natAbs_dvd_natAbs.mpr hd
    have := (multiplicity_dvd_iff_le nz).mp (Saturation.pow_two_dvd_normalized hc J dvd)
    omega
  · obtain ⟨x, hx, eq⟩ := spread_attained L
    have upper := Cap.atMost_iff_spectrum.mp (μ_le_iff.mp h.le) x hx
    have lower := Cap.pos_of_mem_spectrum hx
    rw [← eq, Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff]
    exact Or.inr (Or.inr (by omega))

end GroupOptimization.DeltaModularIP
end
