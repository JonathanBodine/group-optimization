import GeneralDeltaIP.WingMerge.Supplier
import GeneralDeltaIP.WingPairs.Results
import GeneralDeltaIP.BlockAssign.Results

/-! # Merging an admissible family of wings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Wing

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {ι C : Type} {U V : Submodule (ZMod 2) (ι → ZMod 2)}
  {p : ι → C} {P : Set ι → Prop} {D I R X K : Set ι}

variable [Fintype ι] [Fintype C]

omit [Fintype ι] in
/-- Pair sums among the original labels inside a set persist upon
further restricting the space. -/
theorem Sums.subspace {A : Set ι} (h : Sums U D A) (hle : V ≤ U) : Sums V D A := by
  rintro i hi j hj ⟨x,hx,hne⟩
  obtain ⟨k,hk,he⟩ := h i hi j hj ⟨x,hle hx,hne⟩
  exact ⟨k,hk,fun y hy ↦ he _ (hle hy)⟩

omit [Fintype ι] in
theorem Sums.anywhere (h : Sums U D D) : Sums U D Set.univ := by
  intro i hi j hj ne
  obtain ⟨k,_,he⟩ := h i hi j hj ne
  exact ⟨k,Set.mem_univ _,he⟩

theorem System.merge (sys : System U P p I) (h0 : P ∅) (hx : P X)
    (hs : Whole p X) (ha : Active U X) (hk : Private U X K)
    (showX : Sums (center U (mergePins I X K)) X Set.univ)
    (keep : Sums (center U (mergePins I X K)) X X ∨
        (Nat.card X = 3 ∧ X.indicator (1 : ι → ZMod 2) ∈ center U I))
    {i : ι} (hi : i ∈ X) :
    System U P (mergeTag p X i) (mergePins I X K) := by
  have newp := merge_pivots sys.pins hs hi hk
  have hb := merge_partition sys.parts hs hi ha.2.1.le hx h0
  have rank (c : C) :
      finrank (ZMod 2) (project (center U (mergePins I X K)) (fiber (mergeTag p X i) c))
        ≤ 2 := (newp.fiber_rank c).trans_le (hb c).1
  have rankX := rank (p i)
  rw [mergeTag_fiber hs hi] at rankX
  have hx' := pairTest _ X X le_rfl rankX
  refine ⟨hb,newp,?_⟩
  intro c
  dsimp only
  by_cases ne : c = p i
  · rw [ne,mergeTag_fiber hs hi]
    intro _
    refine ⟨ha,(pairTest _ _ _ (Set.subset_univ _) rankX).mpr showX,fun h ↦ ?_⟩
    exact hx'.mpr (keep.resolve_right fun h' ↦ by omega)
  rcases mergeTag_other hs ne with empty | ⟨same,out⟩
  · rw [empty]
    simp
  have hc := rank c
  rw [same] at hc ⊢
  intro hn
  obtain ⟨old,hfull,hlarge⟩ := sys.wings c hn
  have he := merge_project sys.pins hs hi hk
  have keep' : Shows (center U (mergePins I X K)) X X ∨
      X.indicator (1 : ι → ZMod 2) ∈ center U I :=
    keep.imp hx'.mpr And.right
  exact ⟨old,(pairTest _ _ _ (Set.subset_univ _) hc).mpr
    (sums_replace out he merge_keeps keep' hfull.sums),
    fun h ↦ (pairTest _ _ _ le_rfl hc).mpr (sums_external out he (hlarge h).sums)⟩

end GroupOptimization.GeneralDeltaIP.Wing
