import GroupOptimization.DeltaModularIP.ReductionAndCompressionStability.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP.Reduction

open Module Function
open GroupOptimization.DeltaModularIP renaming pin → cleared
open scoped Classical

variable {E C F T : Type}

/-! ## Statements -/

open Shared
open Shared.Block Shared.Block.Replacement in
private theorem detachingOrderOneBlocks_aux (k : ℕ) :
    ∀ {E C : Type} [Fintype E] [Fintype C] (V : BinarySpace E) (p : E → C)
      (𝒟 : Finset C), layers V ≤ k → (∀ c ∈ 𝒟, BadOne V (block p c)) →
      ∃ (𝒟₁ 𝒟₂ : Finset C) (V' : BinarySpace E), Disjoint 𝒟₁ 𝒟₂ ∧ 𝒟₁ ∪ 𝒟₂ = 𝒟 ∧
        Detached V p 𝒟₁ 𝒟₂ V' ∧ dist V V' ≤ 2 * 2 ^ (k + 1) := by
  intro E C _ _ V p 𝒟 hk bad
  have hb (c) (hc : c ∈ 𝒟) : Block.Bad V (Block.fiber p c) :=
    ⟨(conn_eq V _).symm.trans (bad c hc).1, (bad c hc).2⟩
  obtain ⟨Y, H, L, sub, free, dis, union, sides⟩ :=
    Block.select V p 𝒟 (fun c hc ↦ (hb c hc).1)
  have bound := Block.freeBound V p Y free (fun c hc ↦ hb c (sub hc))
  let M := fun c ↦ Binary.sectionSpace V (Block.fiber p c)
  let N := fun c ↦ Binary.project V (Block.fiber p c)
  have packH := pack_on p H M
  have packL := pack_on p L N
  have sep : Disjoint (region p H) (region p L) :=
    Set.disjoint_left.mpr fun _ hi hj ↦ Finset.disjoint_left.mp dis hi hj
  refine ⟨H, L, assemble V (region p H) (region p L) (pack p H M) (pack p L N), dis, union, ?_, ?_⟩
  · change Replaced V p H L _
    intro x
    rw [show region p (H ∪ L) = region p H ∪ region p L by ext; simp [region],
      mem_assemble V packH packL sep, pack_iff, pack_iff]
  refine (distance_assemble V packH packL sep (pack_sections_le p H V) ?_
    (q := Y.card) ?_ ?_).trans (Nat.mul_le_mul_left _ (bound.trans ?_))
  · exact fun x hx ↦ pack_indicator p L N (fun _ _ ↦ ⟨x, hx, rfl⟩)
  · rw [pack_rank]
    exact sides.1
  · rw [pack_rank]
    exact sides.2
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right hk 1)

/-- Lemma B.11 (Detaching order-one blocks). For layer number at most k,
split the disjoint bad blocks into two families. The direct sum of their
sections and projections with the projection on the remainder is at distance
at most 2(2^(2k+6) − 1) from V. -/
theorem detachingOrderOneBlocks (k : ℕ) [Fintype E] [Fintype C] (V : BinarySpace E)
    (p : E → C) (𝒟 : Finset C) (hk : layers V ≤ k) (bad : ∀ c ∈ 𝒟, BadOne V (block p c)) :
    ∃ (𝒟₁ 𝒟₂ : Finset C) (V' : BinarySpace E), Disjoint 𝒟₁ 𝒟₂ ∧ 𝒟₁ ∪ 𝒟₂ = 𝒟 ∧
      Detached V p 𝒟₁ 𝒟₂ V' ∧ dist V V' ≤ 2 * (2 ^ (2 * k + 6) - 1) := by
  obtain ⟨A, B, W, dis, union, detached, bound⟩ := detachingOrderOneBlocks_aux k V p 𝒟 hk bad
  have lt : (2 : ℕ) ^ (k + 1) < 2 ^ (2 * k + 6) := Nat.pow_lt_pow_right (by decide) (by omega)
  exact ⟨A, B, W, dis, union, detached, bound.trans (Nat.mul_le_mul_left 2 (by omega))⟩

end GroupOptimization.DeltaModularIP.Reduction
end
