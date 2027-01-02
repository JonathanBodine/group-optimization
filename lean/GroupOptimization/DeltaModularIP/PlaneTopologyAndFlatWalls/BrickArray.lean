import GroupOptimization.DeltaModularIP.PlaneTopologyAndFlatWalls.BrickArrayHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

/-- Appendix D.7 (W1), Rows and indices of bricks. In the (h−1) by (h−1)
array of bricks, neighbors within a row share a vertical wall edge and
neighbors within an index share a horizontal wall edge. -/
theorem brickArray (h : ℕ) (hh : 2 ≤ h) (a b : Brick h) :
    (a.1 = b.1 → a.2.val + 1 = b.2.val →
      ∃ l ∈ brickLinks a ∩ brickLinks b, l.1.1 = l.2.1) ∧
    (a.1.val + 1 = b.1.val → a.2 = b.2 →
      ∃ l ∈ brickLinks a ∩ brickLinks b, l.1.2 = l.2.2) := by
  constructor
  · intro hr hc
    let x := 2*b.2.val + 2 - b.1.val % 2
    let y := b.1.val + 1
    have ends (c : Brick h) (he : c = a ∨ c = b) :
        (x,y) ∈ brickSites c ∧ (x,y+1) ∈ brickSites c := by
      rcases he with rfl | rfl <;>
        simp only [brickSites, Set.mem_prod, Set.mem_Icc, x, y] <;> omega
    have ha := ends a (.inl rfl)
    have hl : ((x,y),(x,y+1)) ∈ links h :=
      ⟨brickArray_aux_sites a ha.1, brickArray_aux_sites a ha.2, .inr ⟨rfl, by
        rw [Nat.odd_iff]
        dsimp [x,y]
        omega⟩⟩
    exact ⟨_, ⟨⟨hl,ha⟩,⟨hl,ends b (.inr rfl)⟩⟩, rfl⟩
  · exact fun hr hc ↦ brickArray_aux_across a b hr (by dsimp; omega)

end GroupOptimization.DeltaModularIP
end
