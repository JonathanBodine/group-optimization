import GeneralDeltaIP.RankError.Extend
import GeneralDeltaIP.Cost.Basic

/-! # Regular graph comparison for the upper bound of 50ebfa2a14f2a9af

Pin a regular comparison down to the rank of its left projection.
The lost dimension is at most the comparison deficit. Extending that
partial graph does not lose any more of the original overlap.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Module Binary Replication

variable {X Y : Type} [Fintype X] [Fintype Y]
  {V W : Submodule (ZMod 2) (X ⊕ Y → ZMod 2)}

omit [Fintype Y] in
private theorem rank_of_graph (hV : Function.Bijective (fun x : V ↦ x.val ∘ Sum.inl)) :
    finrank (ZMod 2) V = Fintype.card X := by
  let f := read (ZMod 2) (Sum.inl : X → X ⊕ Y)
  rw [(LinearEquiv.ofBijective (f.comp V.subtype) hV).finrank_eq, finrank_pi]

private theorem overlap_rank_le (hV : Function.Injective (fun x : V ↦ x.val ∘ Sum.inl))
    (W : Submodule (ZMod 2) (X ⊕ Y → ZMod 2)) :
    finrank (ZMod 2) ↥(V ⊓ W) ≤ finrank (ZMod 2) (copies W Sum.inl) := by
  let f := read (ZMod 2) (Sum.inl : X → X ⊕ Y)
  have hk : (V ⊓ W) ⊓ LinearMap.ker f = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have he : (⟨x, hx.1.1⟩ : V) = 0 := hV (LinearMap.mem_ker.mp hx.2)
    exact congrArg Subtype.val he
  have h := finrank_map_add_finrank_inf_ker (V ⊓ W) f
  rw [hk, finrank_bot, add_zero] at h
  exact h.ge.trans (Submodule.finrank_mono (Submodule.map_mono inf_le_right))

theorem exists_graph_le_cost (hV : Function.Bijective (fun x : V ↦ x.val ∘ Sum.inl))
    (hW : Regular W) :
    ∃ R : Submodule (ZMod 2) (X ⊕ Y → ZMod 2), Regular R ∧
      Function.Bijective (fun x : R ↦ x.val ∘ Sum.inl) ∧ distance V R ≤ codimSum V W := by
  obtain ⟨P, hp, hpreg, he, hd⟩ := regular_same_image hW
    (read (ZMod 2) (Sum.inl : X → X ⊕ Y))
  change copies P Sum.inl = copies W Sum.inl at he
  change finrank (ZMod 2) P = finrank (ZMod 2) (copies W Sum.inl) at hd
  obtain ⟨R, hr, hrreg, hb⟩ := extend_regular hpreg (by rw [he, hd])
  refine ⟨R, hrreg, hb, ?_⟩
  have := overlap_rank_le hV.1 W
  have := codimSum_add_twice_finrank_inf V W
  have := Submodule.finrank_sup_add_finrank_inf_eq (V ⊓ W) P
  have := Submodule.finrank_mono (show (V ⊓ W) ⊔ P ≤ W from sup_le inf_le_right hp)
  have := Submodule.finrank_mono (show (V ⊓ W) ⊓ P ≤ V ⊓ R from inf_le_inf inf_le_left hr)
  have := rank_of_graph hV
  have := rank_of_graph hb
  unfold distance
  omega

theorem exists_graph (hV : Function.Bijective (fun x : V ↦ x.val ∘ Sum.inl))
    (hW : Regular W) :
    ∃ R : Submodule (ZMod 2) (X ⊕ Y → ZMod 2), Regular R ∧
      Function.Bijective (fun x : R ↦ x.val ∘ Sum.inl) ∧ distance V R ≤ 2 * distance V W := by
  obtain ⟨R, hr, hb, hd⟩ := exists_graph_le_cost hV hW
  exact ⟨R, hr, hb, hd.trans (codimSum_le_twice_distance V W)⟩

end GroupOptimization.GeneralDeltaIP.RankError
