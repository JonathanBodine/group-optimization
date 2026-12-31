import GeneralDeltaChallenges.CellOrder
import GeneralDeltaIP.CellOrder.Cut

/-! # Removing the marks from a controlled cell model

For a cell of the comparison kernel, the distance allowance adds at most
twice the error to the cut order. The complement holds more marked labels
than the resulting small-shore bound, so that bound applies to the cell.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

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

theorem cellOrder : CellOrder :=
  ⟨fun _ _ _ h ↦ h.cutOrder_le,fun _ _ _ _ _ h ↦ h.bounded_cells⟩

end GroupOptimization.GeneralDeltaIP.Pair
