import GeneralDeltaIP.MarkLarge.Cuts

/-! # A connected majority of anchors

Minimize the size of a closed vertex set carrying more anchors than
the separator size. The cut inequality forces a majority. A failure
of propagation would split this set into two smaller closed sets,
each with at most as many anchors as the separator.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset
open scoped Classical

namespace Mass

variable {ι C V : Type} [Fintype C] {G : Ends ι V} {e : C → Fin 3 → ι}
    {D : Set ι} {Z K : Set V} {p : C → V}

theorem reverse {u v : V} (h : Near G D u v) : Near G D v u := by
  obtain ⟨i,hi,a|b⟩ := h
  · exact ⟨i,hi,.inr a⟩
  exact ⟨i,hi,.inl b⟩

theorem connected (closed : Closed G D Z K) (big : 2 * Z.ncard < (tally e p D K).card)
    (minimal : ∀ S ⊂ K, Closed G D Z S → (tally e p D S).card ≤ Z.ncard) :
    Joined G Dᶜ K := by
  intro P step u hu pu v hv
  by_contra nv
  let A := {x ∈ K | P x}
  let B := {x ∈ K | ¬ P x}
  have ac : Closed G D Z A := by
    intro x hx y hy adj
    have mem := closed x hx.1 y hy adj
    exact ⟨mem,step x hx.1 y mem adj hx.2⟩
  have bc : Closed G D Z B := by
    intro x hx y hy adj
    have mem := closed x hx.1 y hy adj
    exact ⟨mem,fun h ↦ hx.2 (step y mem x hx.1 (reverse adj) h)⟩
  have la := minimal A ⟨fun _ h ↦ h.1,fun back ↦ nv (back hv).2⟩ ac
  have lb := minimal B ⟨fun _ h ↦ h.1,fun back ↦ (back hu).2 pu⟩ bc
  have sub : tally e p D K ⊆ tally e p D A ∪ tally e p D B := by
    intro c hc
    obtain ⟨a,b⟩ := mem_tally.mp hc
    by_cases h : P (p c)
    · exact mem_union.mpr (.inl (mem_tally.mpr ⟨a,b,h⟩))
    exact mem_union.mpr (.inr (mem_tally.mpr ⟨a,b,h⟩))
  have := (card_le_card sub).trans (card_union_le _ _)
  omega

end Mass

open Mass

theorem largeSet : LargeSet := by
  intro ι C V _ _ _ G cog e a p D Z net anc clean bound large
  let choices := univ.filter fun K : Set V ↦
    Disjoint K Z ∧ Closed G D Z K ∧ Z.ncard < (tally e p D K).card
  have ne : choices.Nonempty := by
    have := survives anc Z D
    exact ⟨Zᶜ,mem_filter.mpr ⟨mem_univ _,disjoint_compl_left,fun _ _ _ h _ ↦ h,by omega⟩⟩
  obtain ⟨K,hk,minimal⟩ := choices.exists_min_image Set.ncard ne
  obtain ⟨away,closed,many⟩ := (mem_filter.mp hk).2
  have heavy := Mass.big net anc clean bound large closed many
  refine ⟨K,away,connected (e := e) (p := p) closed ?_ ?_,heavy⟩
  · change Fintype.card C < 2 * (tally e p D K).card at heavy
    omega
  intro S sub cl
  by_contra! lt
  exact (Set.ncard_lt_ncard sub).not_ge (minimal S (mem_filter.mpr
    ⟨mem_univ _,away.mono_left sub.1,cl,lt⟩))

end GroupOptimization.GeneralDeltaIP.Mark
