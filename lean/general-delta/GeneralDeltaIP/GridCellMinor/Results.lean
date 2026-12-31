import GeneralDeltaIP.GridCellMinor.Basic
import GeneralDeltaIP.GridCount.Results
import GeneralDeltaIP.GridAssign.Results
import GeneralDeltaIP.GridSlice.Results
import GeneralDeltaIP.GridMasks.Results
import GeneralDeltaIP.GridPickCells.Results

/-! # Forcing two disjoint sides with a column at every cross pair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem cellMinor : CellMinor := cellMinor_of_slice sliceCircuits removeWhole

theorem forceBipartite : ForceBipartite := by
  intro n l r hn hl hr
  obtain ⟨a,ha,sparse⟩ := density n hn
  let c := 2 * 2^a + 1
  obtain ⟨m,pick⟩ := pickCells a l r ha hl hr
  obtain ⟨k,thin⟩ := masksSmall n a c m sparse
  have two : 2 ≤ c := by
    have pos : 0 < 2^a := by positivity
    unfold c
    omega
  obtain ⟨h,hh,pairs⟩ := allPairs n c (k+2) hn two
  refine ⟨k+2,h,by omega,hh,?_⟩
  intro E _ U P exc dir count links
  obtain ⟨V,L,omits,direct,ass⟩ := pairs U P exc dir count links
  obtain ⟨M,des⟩ := ass.describe
  obtain ⟨Q,sub,sz,few⟩ := thin V P L M omits direct ass des (by omega)
  have both := seeBoth V P Q L M a c ass des sub few (Nat.lt_succ_self _)
  obtain ⟨A,B,W,al,br,choice⟩ := pick Q M L sz.ge few both
  obtain ⟨J,bic,left,right⟩ := cellMinor V P Q A B M (used L Q) W direct sub
    (des.subset (used_mono _ sub)) choice
  exact ⟨_,_,_,(paddedExclusion n V J omits).1,bic,left.trans al,right.trans br⟩

end GroupOptimization.GeneralDeltaIP.Grid
