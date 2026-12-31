import GeneralDeltaIP.MarkPool.Pieces

/-! # Selecting a pool of disjoint pieces (30cf0068c35c12f5)

Two distinct extensions cost at least four vertices together, so their
intersection costs no more than the common shore. Saturation gives
disjointness after that shore is removed.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Thinning
open scoped Classical

namespace Selection

variable {ι C V : Type} [Fintype C] [Fintype V] {G : Ends ι V}
  {e : C → Fin 3 → ι} {s : ℕ} {Q : Finset C} {Y S T : Set ι} {c d : C}

theorem separate (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (a : Extension G e Y c S) (b : Extension G e Y d T)
    (ne : c ≠ d) : Disjoint (S \ Y) (T \ Y) := by
  have gain : marks e (S ∪ T) \ marks e Y = {c,d} := by
    rw [join a.clean b.clean,union_sdiff_distrib,a.single,b.single,singleton_union]
  have sub : Y ⊆ S ∪ T := a.sub.trans Set.subset_union_left
  have two : (marks e (S ∪ T) \ marks e Y).card = 2 := by simp [gain,ne]
  have few : minority e (S ∪ T) := by
    change 2 * (marks e (S ∪ T)).card ≤ _
    have := card_sdiff_add_card_eq_card (mono e sub)
    have := h.small
    unfold threshold at large
    omega
  have lower := h.gain sub (clean_union a.clean b.clean).1 few (by omega) two.ge
  have eq : S ∩ T = Y := by
    refine h.full _ (Set.subset_inter a.sub b.sub) (clean_inter a.clean b.clean)
      (down few (Set.inter_subset_left.trans Set.subset_union_left)) ?_
    have := boundaryLaws G S T
    rw [a.total,b.total] at this
    omega
  exact Set.disjoint_left.mpr fun _ hx hy ↦ hx.2 (eq ▸ (show _ ∈ S ∩ T from ⟨hx.1,hy.1⟩))

theorem two (hs : 3 ≤ s) (large : threshold s ≤ Fintype.card C)
    (h : Base G e s Q Y) (get : ∀ c ∈ (marks e Y)ᶜ, ∃ S, Extension G e Y c S) :
    ∃ L, Pool G e s 2 Y (marks e Y)ᶜ L := by
  choose! U spec using get
  refine ⟨fun c ↦ U c \ Y,.inl rfl,h.clean,h.small,h.width_le,?_,?_,?_,h.protect,by simp⟩
  · have := Nat.mul_le_mul_left s (Nat.add_le_add_right h.width_le 1)
    have := h.width_le
    have := h.small
    rw [card_compl]
    unfold threshold at large
    omega
  · intro c hc
    have a := spec c hc
    obtain ⟨clean,eq⟩ := clean_diff a.clean h.clean
    refine ⟨clean,eq.trans a.single,Set.disjoint_left.mpr fun _ hx hy ↦ hy.2 hx,?_⟩
    rw [show Y ∪ (U c \ Y) = U c by
          ext x
          have inc : x ∈ Y → x ∈ U c := fun hx ↦ a.sub hx
          simp; tauto]
    exact a.total
  exact fun c hc d hd ↦ separate hs large h (spec c hc) (spec d hd)

end Selection

open Selection

theorem choosePool : ChoosePool := by
  intro s hs
  refine ⟨threshold s,?_⟩
  intro ι C V _ _ _ G cog e a large net
  obtain ⟨Q,good,best⟩ := Selection.maximal G e
  rcases le_or_gt s Q.card with many|small
  · exact ⟨3,∅,Q,_,three net good many⟩
  obtain ⟨Y,h⟩ := base net hs large small
  exact ⟨2,Y,(marks e Y)ᶜ,two hs large h
    (fun _ hc ↦ extension net hs large h small good best hc)⟩

end GroupOptimization.GeneralDeltaIP.Mark
