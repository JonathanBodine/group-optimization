import GroupOptimization.DeltaModularIP.Shared.Flow.ClipMinimal
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

namespace proximityForSignedFlowsWithTables_aux_moves

open Finset SignedGraph FlowTables Shared.Flow.Trail

variable {A G : Type} {n m k : ℕ}

private lemma next_val {l : ℕ} (i : Fin l) :
    (next i).val = if i.val + 1 = l then 0 else i.val + 1 := by
  unfold next
  dsimp
  split
  · rename_i h
    rw [h,Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma next_inj {l : ℕ} : Function.Injective (@next l) := by
  intro i j h
  have he := congrArg Fin.val h
  rw [next_val,next_val] at he
  apply Fin.ext
  split_ifs at he <;> omega

end proximityForSignedFlowsWithTables_aux_moves
end GroupOptimization.DeltaModularIP
end
