import GeneralDeltaChallenges.KernelGuide
import GeneralDeltaIP.Regularity.Distance
import GeneralDeltaIP.Regularity.Lift

/-! # A rational comparison bounds the saturated binary distance -/

namespace GroupOptimization.GeneralDeltaIP

open Binary Saturation

/-- Saturating the common intersection gives a subspace of the
intersection of the reductions. Its dimension is preserved even if
the latter intersection acquires extra vectors. -/
theorem Saturation.distance_modTwo_le {ι : Type} [Fintype ι]
    (U V : Submodule ℚ (ι → ℚ)) :
    distance (modTwo U) (modTwo V) ≤ distance U V := by
  have h : modTwo (U ⊓ V) ≤ modTwo U ⊓ modTwo V :=
    le_inf (modTwo_mono inf_le_left) (modTwo_mono inf_le_right)
  have hd := Submodule.finrank_mono h
  rw [finrank_modTwo] at hd
  rw [distance, distance, finrank_modTwo, finrank_modTwo]
  exact Nat.sub_le_sub_left hd _

theorem KernelGuide.binaryDistance {k a : ℕ} {I : Instance} {h : ℕ}
    {T : Matrix (Fin h) (Fin I.m) ℤ} (g : KernelGuide k a I T) :
    d₂ I.kernel ≤ k := by
  have hr : Regular (modTwo (Cap.rowSpace T)) := ⟨h, T, g.tu, (tu_lift g.tu).2.symm⟩
  exact (hr.bound _).trans ((distance_modTwo_le _ _).trans g.near)

end GroupOptimization.GeneralDeltaIP
