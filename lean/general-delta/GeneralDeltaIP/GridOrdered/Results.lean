import GeneralDeltaIP.GridOrdered.Append
import GeneralDeltaIP.GridSelect.Results
import GeneralDeltaIP.GridSparse.Results
import GeneralDeltaIP.GridCompress.Results

/-! # Ordered circuits at sufficiently large nullity -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem orderedCircuits : OrderedCircuits := by
  intro n d hn
  induction d with
  | zero =>
    refine ⟨0,fun U e _ _ ↦ ⟨fun _ ↦ ∅,by
      refine ⟨by simp,by simp,by simp,?_⟩
      intro j hj
      rw [band_nil _ (Nat.zero_le _)]
      exact (overlap_right _ _ _).trans ((Capacity.card _ _).trans (by simp))⟩⟩
  | succ d ih =>
    obtain ⟨a,prev⟩ := ih
    obtain ⟨k,hk,sparse⟩ := sparseSuffix n a hn
    obtain ⟨r,select⟩ := selectCircuit n k hn hk
    refine ⟨max r (4*(a+1)),?_⟩
    intro E _ U e exc big
    obtain ⟨C,circ,avoid,low,small⟩ := select U e exc (le_of_max_le_left big)
    obtain ⟨B,dis,large,thin⟩ := sparse U (insert e C) exc (le_of_max_le_right big) low small
    obtain ⟨V,f,omits,h,wide⟩ :=
      compressMark n U (insert e C) B exc (Set.insert_nonempty _ _) dis thin
    obtain ⟨L,list⟩ := prev V f omits (large.trans wide)
    exact appendMarked U V L C B e f d list circ avoid dis h

end GroupOptimization.GeneralDeltaIP.Grid
