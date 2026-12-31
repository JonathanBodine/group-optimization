import GeneralDeltaIP.GridAssign.Induction

/-! # Simultaneous columns in one contraction for all ordered pairs -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

theorem preserveMany : PreserveMany := preserveMany_of_test testPair

theorem assignPairs : AssignPairs := assignPairs_of_links preserveMany makeLink chooseColumns keepColumns

theorem allPairs : AllPairs := by
  intro n c m hn hc
  choose h _pos useAt using fun k ↦ assignPairs n c k 0 hn hc
  let bound := (Finset.range (m*m+1)).sup h
  refine ⟨bound+1,Nat.succ_pos _,?_⟩
  intro E _ U P exc dir size high
  let K := tests P
  have le : K.ncard ≤ m*m := by
    have sub : K ⊆ P ×ˢ P := fun _ q ↦ ⟨q.1,q.2.1⟩
    exact (Set.ncard_le_ncard sub).trans_eq (by rw [Set.ncard_prod,size])
  have low : h K.ncard ≤ bound :=
    Finset.le_sup (f := h) (Finset.mem_range.mpr (Nat.lt_succ_of_le le))
  have linked (q : Set E × Set E) (mem : q ∈ K) :
      PairTest U (⋃₀ P) q.1 q.2 (h K.ncard) := by
    refine PairTest.lower ?_ (low.trans (Nat.le_succ _))
    unfold PairTest
    rw [dir.toPieces.omit_pair mem.1 mem.2.1]
    exact high _ mem.1 _ mem.2.1 mem.2.2
  obtain ⟨B,L,zero,assign,_⟩ :=
    useAt K.ncard U P K ∅ exc dir Set.Subset.rfl rfl (by simp) linked
  exact ⟨center U B,L,(paddedExclusion n U B exc).1,(keepColumns _ _ _ dir zero).1,assign⟩

end GroupOptimization.GeneralDeltaIP.Grid
