import GeneralDeltaChallenges.LinkageStrip
import GeneralDeltaIP.LinkageHalves.Results
import GeneralDeltaIP.StripEdges.Results
import GeneralDeltaIP.StripObserve.Results

/-! # Applying the width bound and Menger to the same experiment -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

open Exterior Strip Relations Block

theorem clearedCut : ClearedCut := by
  rintro F M J E V _ _ _ _ T D H R C q w a b A B L le ⟨p,one,sub,eq⟩ lay size
  apply smallCut a b A B L w lay size
  rw [← eq]
  let U := center (stripSystem T D H R) ((Sum.inl '' H) ∩ (Sum.inl '' C))
  let K : Set (F ⊕ M) := leftOver (Sum.inl '' H) (Sum.inl '' R) (Sum.inl '' C)
  apply (widthRead U (ends M q ∪ K) p one (sub.trans Set.subset_union_right)).trans
  unfold clears clear at le
  convert le using 2

theorem linkedStrip : LinkedStrip := by
  intro unique h
  obtain ⟨w,change⟩ := clearObservations unique h
  refine ⟨w,?_⟩
  intro F M J _ _ _ T D H R q small dis apart
  obtain ⟨C,sub,same,bound⟩ := change T D H R q small dis apart
  exact ⟨C,sub,same,fun a b A B L ↦ clearedCut T D H R C q w a b A B L bound⟩

end GroupOptimization.GeneralDeltaIP.Linkage
