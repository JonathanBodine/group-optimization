import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared

/-- Equation (B.5), the second family in Lemma B.11. With Y the selected
subfamily of largest size q, the projection ranks of the blocks of 𝒟₂
sum to at most the rank of their joint section plus q. -/
theorem secondFamilyRank [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
    (𝒟 Y : Finset C) (h : ∀ c ∈ 𝒟, BadOne V (block p c))
    (hY : LargestSelection V p 𝒟 Y) :
    let 𝒟₂ := secondFamily V p 𝒟 Y
    ∑ c ∈ 𝒟₂, r V (block p c) ≤
      finrank (ZMod 2) (sect V (blocksUnion p 𝒟₂)) + Y.card := by
  intro L
  let D := (𝒟 \ Y).filter fun c ↦
    r V (blocksUnion p (insert c Y)) = r V (blocksUnion p Y) + r V (block p c)
  have one (c) (hc : c ∈ 𝒟) : Binary.cutOrder V (Block.fiber p c) = 1 :=
    (conn_eq V _).symm.trans (h c hc).1
  have free : Block.Free V p Y := (conn_eq V _).symm.trans hY.2.1
  have dis : Disjoint Y D := Finset.disjoint_left.mpr fun _ hy hd ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).2 hy
  have step (c) (hc : c ∈ D) :
      Block.Selection.s V p Y + Block.Selection.r V p {c} ≤
        Block.Selection.s V p (insert c Y) := by
    obtain ⟨hout, add⟩ := Finset.mem_filter.mp hc
    obtain ⟨ct, cy⟩ := Finset.mem_sdiff.mp hout
    have fail : ¬ Block.Free V p (insert c Y) := by
      intro more
      have := hY.2.2 _ (Finset.insert_subset ct hY.1) ((conn_eq V _).trans more)
      rw [Finset.card_insert_of_notMem cy] at this
      omega
    apply (Block.Selection.obstruction V p (one c ct) free cy fail).resolve_left
    have gap := Block.Selection.rank V p {c}
    rw [Block.Selection.single, one c ct] at gap
    rw [show r V (block p c) = Block.Selection.r V p {c} by
      rw [Block.Selection.r, Block.Selection.single]; rfl] at add
    change Block.Selection.r V p (insert c Y) =
      Block.Selection.r V p Y + Block.Selection.r V p {c} at add
    omega
  have sum := Block.Selection.sum_section V p Y D step
  have total := Block.Selection.rank V p Y
  rw [show Binary.cutOrder V (Block.region p Y) = Y.card from free] at total
  have eq : Block.Selection.r V p Y = Block.projectionRank V p Y :=
    (Block.freeRanks V p Y (fun c hc ↦ one c (hY.1 hc)) free).1
  have union : Block.projectionRank V p (Y ∪ D) =
      Block.projectionRank V p Y + Block.projectionRank V p D := Finset.sum_union dis
  change Block.projectionRank V p (Y ∪ D) ≤ Block.Selection.s V p (Y ∪ D) + Y.card
  omega

end GroupOptimization.DeltaModularIP.Reduction
end
