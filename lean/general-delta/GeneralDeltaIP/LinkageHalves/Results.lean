import GeneralDeltaIP.LinkageHalves.Basic
import GeneralDeltaIP.LinkageSplit.Results
import GeneralDeltaIP.TraversalWidth.Results

/-! # Linked separators from the traversal bound -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Linkage

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal

variable {E V I J : Type} {a b : E → V} {X Y Z : Set E}
    {A B C D F G K S T : Set V} {P L : Set (Set V)} {i j u v : V} {m n k r w : ℕ}

theorem halves : Halves := halves_of_split split

theorem smallCut : SmallCut := by
  intro E V _ _ a b A B L w lay size le
  obtain ⟨D,K,P,cut,pack,eq⟩ := exactBarrier a b A B
  obtain ⟨f,g,left,right,_⟩ := halves a b A B D K P cut pack eq
  refine ⟨D,K,cut,?_,⟨f,left⟩,⟨g,right⟩⟩
  by_contra! many
  have mesh : Mesh a b L P := ⟨lay.1,pack.1,lay.2.1,
    fun S h ↦ (pack.2 S h).1,fun U hu S hs ↦ lay.2.2 S (pack.2 S hs) U hu⟩
  exact (wide a b L P w mesh size (by omega)).not_ge le

end GroupOptimization.GeneralDeltaIP.Linkage
