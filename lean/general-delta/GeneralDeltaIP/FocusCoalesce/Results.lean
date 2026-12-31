import GeneralDeltaChallenges.FocusCore

/-! # Coalescing blocks that see the same single reading -/

namespace GroupOptimization.GeneralDeltaIP.Focus

open Block

theorem coalesce_of_parts (mrg : Merge) (ord : UnitOrder) (small : SmallUnion)
    (many : Many) : Coalesce := by
  intro E M C _ _ _ U Z p q f view P tangle fibers single
  have size := many U Z p q f view P tangle fibers
  obtain ⟨m⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card M by omega)
  have choose (c : C) : ∃ i : M, ∀ j ∈ q c, j = i := by
    by_cases h : (q c).Nonempty
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun _ hj ↦ single c hj hi⟩
    exact ⟨m,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
  choose d hd using choose
  have cover (i : M) : seen q (fiber d i) = {i} := by
    ext j
    constructor
    · rintro ⟨c,hc,hj⟩
      exact (hd c j hj).trans hc
    rintro (rfl : j = i)
    obtain ⟨c,hc⟩ := view.cover j
    exact ⟨c,(hd c j hc).symm,hc⟩
  have merged := mrg U Z p q f view d
  rw [show (fun i ↦ seen q (fiber d i)) = units M from funext cover] at merged
  have bound := ord U Z (d ∘ p) f merged
  refine ⟨d ∘ p,merged,?_,?_,?_⟩
  · intro A ha
    exact tangle.orient _ ((bound A).trans ha)
  · intro A B D ha hb hd pa pb pd eq
    apply tangle.avoid _ _ _ ((bound A).trans ha) ((bound B).trans hb)
      ((bound D).trans hd) pa pb pd
    rw [← Set.preimage_union,← Set.preimage_union,eq,Set.preimage_univ]
  · intro i
    apply small U Z p q f view P tangle fibers (fiber d i)
    rw [cover,Set.ncard_singleton]
    decide

end GroupOptimization.GeneralDeltaIP.Focus
