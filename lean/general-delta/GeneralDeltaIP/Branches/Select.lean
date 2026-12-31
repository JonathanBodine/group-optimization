import GeneralDeltaChallenges.Branches
import GeneralDeltaIP.Binary.Metric

/-! # Selecting generators modulo the original equations -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain.Branches

open Binary Matrix Module Submodule

variable {N m : ℕ}

/-- Keep a row basis in the quotient, including the empty basis when all rows
are redundant modulo the input space. -/
theorem select (L : Submodule ℚ (Fin N → ℚ)) (A : Matrix (Fin m) (Fin N) ℤ) :
    ∃ (j : ℕ) (f : Fin j ↪ Fin m),
      finrank ℚ L + j = finrank ℚ ↥(L ⊔ Cap.rowSpace A) ∧
      Cap.rowSpace (A.submatrix f id) ≤ Cap.rowSpace A ∧
      L ⊔ Cap.rowSpace (A.submatrix f id) = L ⊔ Cap.rowSpace A := by
  classical
  let u := L.mkQ ∘ (A.map (Int.castRingHom ℚ)).row
  obtain ⟨κ, g, hg, hs, hi⟩ := exists_linearIndependent' ℚ u
  let _ : Finite κ := Finite.of_injective g hg
  let _ := Fintype.ofFinite κ
  let e := (Fintype.equivFin κ).symm
  let f : Fin (Fintype.card κ) ↪ Fin m := ⟨g ∘ e, hg.comp e.injective⟩
  have hu : (Cap.rowSpace A).map L.mkQ = span ℚ (Set.range u) := by
    rw [Cap.rowSpace, map_span, ← Set.range_comp]
  have hq : (Cap.rowSpace (A.submatrix f id)).map L.mkQ = (Cap.rowSpace A).map L.mkQ := by
    rw [hu, Cap.rowSpace, map_span, ← Set.range_comp]
    change span ℚ (Set.range ((u ∘ g) ∘ e)) = _
    rw [e.surjective.range_comp, hs]
  refine ⟨_, f, ?_, ?_, ?_⟩
  · have hd := finrank_map_add_finrank_inf_ker (Cap.rowSpace A) L.mkQ
    rw [hu, ← hs, finrank_span_eq_card hi, ker_mkQ, inf_comm] at hd
    have := finrank_sup_add_finrank_inf_eq L (Cap.rowSpace A)
    omega
  · apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact subset_span ⟨f i, rfl⟩
  · have h := congrArg (comap L.mkQ) hq
    rw [comap_map_eq, comap_map_eq, ker_mkQ, sup_comm, sup_comm _ L] at h
    exact h

end GroupOptimization.GeneralDeltaIP.Gain.Branches
