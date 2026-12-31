import GeneralDeltaIP.Complement.Basic
import GeneralDeltaIP.Nested.Results
import GeneralDeltaIP.ThinTransport.Results
import GeneralDeltaChallenges.Frame

/-! # Changing the equation basis in a pricing panel

A saturated basis need only exist in the proof of the minor bounds.
The chosen gain rows remain complementary, and both gain hypotheses
descend to the original equations because their integer kernels agree.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap Saturation Intersection

theorem replaceTop {N h q r D : ℕ} {T : Matrix (Fin h) (Fin N) ℤ}
    {K : Matrix (Fin q) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (full : LinearIndependent ℚ (overQ T).row) (cap : rho (rowSpace T) ≤ D)
    (hw : Additional T K W) :
    ∃ U : Matrix (Fin h) (Fin N) ℤ, MaxMinors U D ∧ rowSpace U = rowSpace T ∧
      Additional U K W := by
  have dim : finrank ℤ (integralPoints (rowSpace T)) = h := by
    rw [finrank_integralPoints]
    exact (show Presents T (rowSpace T) from ⟨full, rfl⟩).dim
  let b := (Module.finBasis ℤ (integralPoints (rowSpace T))).reindex (finCongr dim)
  have same := (presents_rows b).2
  have joint : rowSpace (stack (rows b) W) = rowSpace (stack T W) := by
    rw [Complement.stack_space, Complement.stack_space, same]
  refine ⟨rows b, ⟨?_, fun I ↦ (maximal_bound b I).trans cap⟩, same,
    hw.selected, ?_, ?_⟩
  · obtain ⟨I, eq⟩ := attains b
    exact ⟨I, Int.natAbs_ne_zero.mp (eq.trans_ne (rho_pos _).ne')⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change h + r = finrank ℚ (rowSpace (stack (rows b) W))
    rw [joint]
    exact (show Presents (stack T W) _ from ⟨hw.full, rfl⟩).dim.symm
  · rw [joint, same, hw.span]

theorem topEffects {N h r B d : ℕ} {U T : Matrix (Fin h) (Fin N) ℤ}
    {W : Matrix (Fin r) (Fin N) ℤ} (eq : rowSpace U = rowSpace T)
    (hs : Splits U W B) (hg : FullGains U W d) : Splits T W B ∧ FullGains T W d := by
  have ker (x : Fin N → ℤ) : U *ᵥ x = 0 ↔ T *ᵥ x = 0 :=
    ⟨fun hx ↦ int_combined_kernel_mono (eq.ge.trans le_sup_left) hx hx,
     fun hx ↦ int_combined_kernel_mono (eq.le.trans le_sup_left) hx hx⟩
  simpa only [Splits, FullGains, ker] using And.intro hs hg

end GroupOptimization.GeneralDeltaIP.Gain
