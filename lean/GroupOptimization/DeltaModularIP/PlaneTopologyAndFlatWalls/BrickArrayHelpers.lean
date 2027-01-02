import Challenges.DeltaModularIP.Shared.Disks
import GraphMinor.Compute.SpecsCrossingReductionProved
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.LocalPrograms
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Order.Ideal
import Mathlib.Topology.Compactness.Lindelof

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module
open scoped Classical
open Function
open PlaneWall

theorem brickArray_aux_sites {h : ℕ} (a : Brick h) : brickSites a ⊆ sites h := by
  rintro ⟨x,y⟩ hu
  simp only [brickSites, Set.mem_prod, Set.mem_Icc, sites, Set.mem_ofPred_eq, ne_eq,
    Prod.mk.injEq] at hu ⊢
  split <;> omega

theorem brickArray_aux_across {h : ℕ} (a b : Brick h)
    (hr : a.1.val + 1 = b.1.val)
    (hx : let x := fun c : Brick h ↦ 2*c.2.val + 2 - c.1.val % 2
          x a ≤ x b + 1 ∧ x b ≤ x a + 1) :
    ∃ l ∈ brickLinks a ∩ brickLinks b, l.1.2 = l.2.2 := by
  let x := max (2*a.2.val + 2 - a.1.val % 2) (2*b.2.val + 2 - b.1.val % 2)
  let y := b.1.val + 1
  have ends (c : Brick h) (hc : c = a ∨ c = b) :
      (x,y) ∈ brickSites c ∧ (x+1,y) ∈ brickSites c := by
    dsimp only at hx
    rcases hc with rfl | rfl <;>
      simp only [brickSites, Set.mem_prod, Set.mem_Icc, x, y] <;> omega
  have ha := ends a (.inl rfl)
  have hl : ((x,y),(x+1,y)) ∈ links h :=
    ⟨brickArray_aux_sites a ha.1, brickArray_aux_sites a ha.2, .inl rfl⟩
  exact ⟨_, ⟨⟨hl,ha⟩,⟨hl,ends b (.inr rfl)⟩⟩, rfl⟩

end GroupOptimization.DeltaModularIP
end
