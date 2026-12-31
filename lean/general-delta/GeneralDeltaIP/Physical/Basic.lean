import GeneralDeltaChallenges.Physical
import GeneralDeltaIP.Packing.Results

/-!
# A raw determinant witness for physical binary minors

The input rows of the transposed presentation can be dependent over
the binary field. Transfer a list from a binary basis back along the
identity restriction. The adapted determinant argument only requires
rational independence of the presentation rows.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP

open Binary Matrix Replication Triangular

variable {ι κ η : Type} [Fintype ι] {r D s : ℕ} {A : Matrix ι (Fin r) ℤ}
  {V : Submodule (ZMod 2) (κ → ZMod 2)}

/-- Redundant binary rows still allow all the tests of a suitable lift
of a basis. No independence assumption in either field is needed here. -/
theorem Triangular.tau_rowSpace_le_maxLength (T : Matrix (Fin r) ι ℤ) :
    tau (rowSpace T) ≤ maxLength T := by
  have h : Restriction T ∅ id (rowSpace T) := by
    intro y
    rw [mem_rowSpace_iff]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, fun _ he => he.elim, ht⟩, fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩
  exact h.tau_le_maxLength

/-- The full triangular length on the input itself occurs as a lower
bound on the two-adic valuation of a nonzero physical determinant. -/
theorem exists_physical_minor (hr : (A.map (Int.castRingHom ℚ)).rank = r) :
    ∃ I : Fin r → ι, (A.submatrix I id).det ≠ 0 ∧
      2 ^ maxLength Aᵀ ∣ (A.submatrix I id).det.natAbs := by
  obtain ⟨x, _, hl⟩ := exists_longest Aᵀ
  obtain ⟨I, ha⟩ := exists_adapted (Cap.presents_transpose A hr) x
  refine ⟨I, ?_⟩
  simpa only [Cap.magnitude, ← transpose_submatrix, det_transpose] using
    And.intro ha.nonsingular (hl.pow_two_dvd_magnitude ha)

theorem physicalPacking : PhysicalPacking := by
  intro ι κ η _ r A V e s hr hm hs
  obtain ⟨h, h'⟩ := packingBound _ _ e s hm hs
  obtain ⟨I, hn, hd⟩ := exists_physical_minor hr
  exact ⟨I, hn, (pow_dvd_pow 2 (h.trans (h'.trans (tau_rowSpace_le_maxLength Aᵀ)))).trans hd⟩

theorem Minor.physicalPacking_le_log (hm : Minor (rowSpace Aᵀ) V)
    (hr : (A.map (Int.castRingHom ℚ)).rank = r)
    (hc : ∀ I : Fin r → ι, (A.submatrix I id).det.natAbs ≤ D)
    {e : η ≃ κ} (hs : NonregularSum (copies V e) s) : s ≤ Nat.log 2 D := by
  obtain ⟨I, hn, hd⟩ := physicalPacking A V e s hr hm hs
  exact Nat.le_log_of_pow_le (by decide) ((Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd).trans (hc I))

theorem physicalCapThreePacking : PhysicalCapThreePacking := by
  intro ι κ η θ _ r A V e X Y hr hc hm he
  by_contra! h
  have hs : NonregularSum (copies V e) 2 := he.symm ▸ NonregularSum.cons h.1 (.one h.2)
  exact (by decide : ¬ 2 ≤ Nat.log 2 3) (hm.physicalPacking_le_log hr hc hs)

end GroupOptimization.GeneralDeltaIP
