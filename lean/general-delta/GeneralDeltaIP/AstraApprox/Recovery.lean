import GeneralDeltaChallenges.AstraRecovery
import GeneralDeltaIP.Paper4.Recovery
import GeneralDeltaIP.Comparison.Results
import GeneralDeltaIP.Replication.Read
import GeneralDeltaIP.Minors.Basic

/-! # Theorem A. Use the minor-closed distance guarantee for constructive TU recovery -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical


open Binary Saturation

theorem minor_distance {E X : Type} [Fintype E] [Fintype X]
    {U : Submodule (ZMod 2) (E → ZMod 2)} {V : Submodule (ZMod 2) (X → ZMod 2)}
    (h : HasMinor U V) : regularDistance V ≤ regularDistance U := by
  obtain ⟨Y,W,m,e,rfl⟩ := h
  letI := Fintype.ofEquiv _ e
  exact (Replication.regularDistance_copies_le e W).trans m.regularDistance_le

theorem nearRegular : NearRegular := by
  intro D pos
  obtain ⟨a,u⟩ := boundedDistance D pos
  have bound (n : ℕ) : n ≤ RecoverRegular.budget n := by
    cases n with
    | zero => exact Nat.zero_le _
    | succ n => rw [RecoverRegular.budget]; unfold RecoverRegular.terminal RecoverRegular.width; omega
  refine ⟨_,a,(show a ≤ 2*a by omega).trans (bound _),?_,Paper.S4.regularRecovery.1 a⟩
  intro E X _ _ L V cap h
  have f : regularDistance (modTwo L) ≤ a := u L (Cap.rho_le_iff.mp cap)
  rcases h with h|h
  · exact (minor_distance h).trans f
  exact (minor_distance h).trans ((regularDistance_dual _).le.trans f)

end GroupOptimization.GeneralDeltaIP.Astra
