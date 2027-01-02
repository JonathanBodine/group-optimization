import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.BasicProperties
import GroupOptimization.DeltaModularIP.BinaryReductionAndRegularity.RegularRecovery
import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Comparison

/-!
# Theorem A. Bounded distance to regularity of binary reductions
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

/-- Theorem A (Section 3.1). At bounded μ, every coordinate minor of the binary
reduction or its dual is within a common bound C of a regular space. From a basis
of the minor alone, find a full-row-rank TU witness within C in polynomial bit time. -/
theorem boundedDistanceToRegularity (D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℕ, RegularBound D C := by
  obtain ⟨a, ha⟩ := Shared.boundedDistance D hD
  have bound {X : Type} [Fintype X] (V : BinarySpace X) (hv : ReductionMinor D V) :
      dreg V ≤ a := by
    obtain ⟨E, hE, L, hL, hmin⟩ := hv
    have minor {Y : Type} [Fintype Y] (U : BinarySpace Y) (m : CoordinateMinor U V) :=
      (basicProperties U U U ∅).2.2.1.2 V m
    have near := ha L (μ_le_iff.mp hL)
    rcases hmin with h | h
    · exact (minor _ h).trans near
    apply (minor _ h).trans
    rw [(basicProperties (bin L) (bin L) (bin L) ∅).2.2.1.1]
    exact near
  obtain ⟨k, q, d, e, run⟩ := regularRecovery a
  refine ⟨max a k, fun V h ↦ (bound V h).trans (le_max_left ..), q, d, e, ?_⟩
  intro r n A independent hA
  obtain ⟨t, out, ht, hc, htime, hbits, p, T, tu, rows, hd, hout⟩ :=
    run A independent (Shared.Binary.regularDistance_le_iff.mp (bound _ hA))
  exact ⟨t, out, ht, hc, htime, hbits, p, T, tu, rows, hd.trans (le_max_right ..), hout⟩

end GroupOptimization.DeltaModularIP
