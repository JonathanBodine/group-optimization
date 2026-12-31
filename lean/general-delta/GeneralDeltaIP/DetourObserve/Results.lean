import GeneralDeltaIP.DetourTwo.Results
import GeneralDeltaIP.DetourThin.Results
import GeneralDeltaIP.DetourValues.Results

/-! # A bound on the support of one row on separated sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Detour

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision BoxGrid Switch

variable {E V I J R : Type} {a z : E → V} {e : E} {C : I → V → ℚ}
    {p b d h k m n : ℕ} {S : Set V}

theorem observed : Observed := by
  intro d
  obtain ⟨A,finite,uniform⟩ := pinValues d
  refine ⟨A,finite,?_⟩
  intro E V I _ _ _ a z e C bypass neutral cap t star i
  let P := Set.range (Sum.inl : Others e → Others e ⊕ I)
  let S := pins a z e I t
  let x := obs a z e C (signal t)
  have live : x ∈ pinned (model a z e C) S := by
    refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    funext j
    obtain ⟨_,⟨j,hj,rfl⟩⟩ := j
    change signal t (z j.val) - signal t (a j.val) = 0
    change t (a j.val) = t (z j.val) at hj
    simp [signal,hj]
  refine uniform (model a z e C) P S cap (twoParameters a z e C t neutral star)
    (fun y hy empty ↦ determined a z e C bypass neutral y hy
      (fun j ↦ empty _ (Set.mem_range_self j))) x live ?_ (.inr i)
  rintro _ ⟨j,rfl⟩
  change small (signal t (z j.val) - signal t (a j.val))
  unfold signal small
  split_ifs <;> norm_num

theorem thinRows : ThinRows := thinFrom observed

end GroupOptimization.GeneralDeltaIP.Detour
