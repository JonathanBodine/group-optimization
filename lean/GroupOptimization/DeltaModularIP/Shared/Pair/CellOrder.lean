import GroupOptimization.DeltaModularIP.Shared.Mark.Zones

/-! # From marked cells to bounded blocks

A cell has at most three public vertices, with one parity constraint.
This controls its cut order. If the original space has controlled shores,
enough marks outside each cell then force the cell itself to be small.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary

/-- A comparison in the dual polarity by a kernel on a direct sum of
blocks of size at most `d`. The marking is no longer needed. -/
def BoundedModel {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))
    (b d : ℕ) : Prop :=
  ∃ (C V : Type) (_ : Fintype C) (_ : Fintype V) (tag : ι → C)
      (A W : Submodule (ZMod 2) (ι → ZMod 2))
      (f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Cells A tag f ∧
      ∀ c, Nat.card ↥(tag ⁻¹' {c}) ≤ d

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Removing the marks from a controlled cell model

For a cell of the comparison kernel, the distance allowance adds at most
twice the error to the cut order. The complement holds more marked labels
than the resulting small-shore bound, so that bound applies to the cell.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Binary

variable {ι : Type} [Fintype ι] {U W : Submodule (ZMod 2) (ι → ZMod 2)}
variable {b l n : ℕ} {g : ℕ → ℕ}

theorem controlled_cell_size {S Q : Set ι} {w : ℕ} (hc : Minimum.Controlled U g)
    (hg : Monotone g) (ho : cutOrder U S ≤ w)
    (hl : Nat.card ↥(Q ∩ S) ≤ l) (hq : l + g w < Nat.card Q) :
    Nat.card S ≤ g w := by
  rcases min_le_iff.mp ((hc S).trans (hg ho)) with h | h
  · exact h
  have htotal := Set.ncard_inter_add_ncard_sdiff_eq_ncard Q S
  have hsub : (Q \ S).ncard ≤ Sᶜ.ncard := Set.ncard_le_ncard (fun _ hx ↦ hx.2)
  simp only [Nat.card_coe_set_eq] at h hl hq
  omega

theorem cutOrder_le_of_dual_distance (hd : distance U W ≤ b) (S : Set ι)
    (hS : cutOrder (dual W) S ≤ 2) : cutOrder U S ≤ 2 + 2 * b := by
  rw [cutOrder_dual] at hS
  exact (cutOrder_le_add_two_mul_distance U W S).trans
    (Nat.add_le_add hS (Nat.mul_le_mul_left _ hd))

theorem Model.bounded_cells (hm : Model U b l n) (hc : Minimum.Controlled U g)
    (hg : Monotone g) (hn : l + g (2 + 2 * b) < n) :
    BoundedModel U b (g (2 + 2 * b)) := by
  obtain ⟨C,V,i,j,tag,A,W,f,Q,hw,hd,he,hcells,hl,hq⟩ := hm
  refine ⟨C,V,i,j,tag,A,W,f,hw,hd,he,hcells,fun c ↦ ?_⟩
  apply controlled_cell_size hc hg _ (hl c) (hn.trans_le hq)
  apply cutOrder_le_of_dual_distance hd
  rw [he]
  exact hcells.cutOrder_le c

end GroupOptimization.DeltaModularIP.Shared.Pair

/-! # Pair joins on two large shores and the resulting small cells -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.Pair

open Finset Matrix Module Binary Function Clique
open scoped Classical

def shore {E : Type} (S : Set E) (i : E) : Bool := decide (i ∈ S)

end GroupOptimization.DeltaModularIP.Shared.Pair

end
