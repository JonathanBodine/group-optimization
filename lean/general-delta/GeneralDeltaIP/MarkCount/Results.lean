import GeneralDeltaIP.MarkCount.Stripe

/-! # Combining charges from up to four centers

Any charged offset has a center witnessing the positive-side mark.
If the other price is negative, that endpoint is unmarked at every
center, in particular at the same witness.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

theorem markCount : MarkCount := by
  intro V G A a g R C sub size prices x hx y hy edge
  let events (z : V) := (range g).filter fun t ↦
    charge (a x) (a y) (stripe g (R.dist z x) (a x) t) (stripe g (R.dist z y) (a y) t)
  have cover : (range g).filter (R.costs C x y) ⊆ C.biUnion events := by
    intro t ht
    obtain ⟨mem, paid⟩ := mem_filter.mp ht
    rcases paid with ⟨pos, ⟨z, hz, hit⟩, other⟩ | ⟨pos, ⟨z, hz, hit⟩, other⟩
    · exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, Or.inl ⟨pos, hit,
        other.imp_right fun miss seen ↦ miss ⟨z, hz, seen⟩⟩⟩⟩
    exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨mem, Or.inr ⟨pos, hit,
      other.imp_right fun miss seen ↦ miss ⟨z, hz, seen⟩⟩⟩⟩
  have cost (z) (hz : z ∈ C) : (events z).card ≤ 8 * length a x y := by
    have nn := prices hx hy edge
    have left := R.step z (sub hz) x hx y hy edge
    have right := R.step z (sub hz) y hy x hx (G.sym edge)
    unfold length at left right
    exact stripeCount g _ _ _ _ nn (by omega) (by omega)
  exact (card_le_card cover).trans ((card_biUnion_le_card_mul C events _ cost).trans
    ((Nat.mul_le_mul_right _ size).trans_eq (Nat.mul_assoc 4 8 _).symm))

end GroupOptimization.GeneralDeltaIP.Stable
