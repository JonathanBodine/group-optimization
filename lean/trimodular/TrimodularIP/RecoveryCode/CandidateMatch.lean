import TrimodularIP.RecoveryCode.Trial
import TrimodularIP.Algorithm.Trial

/-! # Agreement of the direct checks after fixing every row in Theorem 3.6 -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

theorem checkBits_candidate {m n T : ℕ} {X Y : UnitBox (Fin m) n} {w : Vec ℤ n} {t : ℤ}
    (h : Fixing w t T X Y) (hy : ∀ i, i ∈ Y.fixed) :
    X.checkBits Y w t =
      if consistent Y w t (candidate h.valid) then some (candidate h.valid) else none := by
  split
  · rename_i hc
    apply checkBits_complete h hy
    refine ⟨⟨fun i ↦ ?_,fun i _ ↦ ?_⟩,hc.2⟩
    · rw [slack_bits,hc.1,Int.cast_zero]
      exact ⟨le_rfl,zero_le_one⟩
    rw [slack_bits,hc.1,Int.cast_zero]
  rename_i hc
  unfold checkBits
  dsimp only
  split
  · rename_i he
    exfalso
    apply hc
    have hz := he.2.1.symm ▸ he.1
    refine consistent_of_solution h.valid hy ⟨⟨fun i ↦ ?_, fun i _ ↦ ?_⟩,he.2.2.2⟩
    · rw [hz]
      exact ⟨le_rfl,zero_le_one⟩
    rw [hz]
    rfl
  rfl

end GroupOptimization.TrimodularIP.UnitBox.Recovery
