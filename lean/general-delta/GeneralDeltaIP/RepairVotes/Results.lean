import GeneralDeltaChallenges.RepairExchange
import GeneralDeltaIP.RepairBasics.Results
import GeneralDeltaIP.RepairChart.Results
import GeneralDeltaIP.RepairUnits.Results

/-! # Two agreeing lists after a pin is released -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Module Relations Block
open scoped Classical

variable {I : Type} {W : Space I} {D B : Set I} {d e : I} {x : Bits I}

/-- A nonzero word invisible on the list after exchanging the pins
would produce a word of the old section agreeing with the release. -/
private theorem detect_exchange (rel : release W D d x)
    (detect : sees (center W D) B) (bad : ¬ agrees (center W D) (insert e B) x) :
    sees (center (center W (D \ {d})) {e}) B := by
  intro z hz zero
  obtain ⟨mem,pinned⟩ := mem_cut.mp hz
  obtain ⟨inside,off⟩ := mem_cut.mp mem
  by_cases zd : z d = 0
  · refine detect z (mem_cut.mpr ⟨inside,?_⟩) zero
    intro i hi
    by_cases eq : i = d
    · rwa [eq]
    exact off i ⟨hi,eq⟩
  exfalso
  apply bad
  refine ⟨x-z,mem_cut.mpr ⟨W.sub_mem rel.1 inside,?_⟩,?_⟩
  · intro i hi
    rw [Pi.sub_apply,rel.2 i hi]
    by_cases eq : i = d
    · rw [eq,ite_eq_left rfl,(by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ zd,sub_self]
    rw [ite_eq_right eq,off i ⟨hi,eq⟩,sub_zero]
  rintro i (rfl|hi)
  · rw [Pi.sub_apply,pinned i rfl,sub_zero]
  rw [Pi.sub_apply,zero i hi,sub_zero]

private theorem exchange_rank [Fintype I] (hd : d ∈ D) (rel : release W D d x)
    (basis : chart (center W D) B) (detect : sees (center (center W (D \ {d})) {e}) B) :
    finrank (ZMod 2) (center (center W (D \ {d})) {e}) = finrank (ZMod 2) (center W D) := by
  let L := center W (D \ {d})
  have mem : x ∈ L := by
    apply mem_cut.mpr
    exact ⟨rel.1,fun i hi ↦ (rel.2 i hi.1).trans (ite_eq_right hi.2)⟩
  have strict : finrank (ZMod 2) (center W D) < finrank (ZMod 2) L := by
    by_contra! bound
    have eq : center W D = L :=
      Submodule.eq_of_le_of_finrank_le (cut_sub le_rfl Set.sdiff_subset) bound
    have zero := (mem_cut.mp (eq.symm ▸ mem)).2 d hd
    simp [rel.2 d hd] at zero
  have lower := sectionRank L {e}
  rw [Set.ncard_singleton] at lower
  have upper := sectionRank (center L {e}) B
  have vanish : center (center L {e}) B = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    exact detect z hz.1 (mem_cut.mp hz).2
  rw [vanish,finrank_bot,zero_add,← (rankRules _ B).2.1.mp basis.2,
    (rankRules _ B).1.mp basis.1] at upper
  exact le_antisymm upper (Nat.le_of_lt_succ (strict.trans_le lower))

theorem votes_of_pins (ex : ExchangeSection) : Votes := by
  intro I _ U O K u H D pins W Y B info basis d hd x rel exceptional e he
  by_contra fail
  have only : ∃ p : Fin 3, ∀ i, i ≠ p → ¬ agrees Y (insert e (B i)) x := by
    by_cases h : ∃ p, agrees Y (insert e (B p)) x
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun i ne hi ↦ fail ⟨i,p,ne,hi,hp⟩⟩
    exact ⟨0,fun i _ hi ↦ h ⟨i,hi⟩⟩
  obtain ⟨p,miss⟩ := only
  let Z := center (center W (D \ {d})) {e}
  have detect (i) (ne : i ≠ p) : sees Z (B i) :=
    detect_exchange rel (basis i).1 (miss i ne)
  obtain ⟨i,ne⟩ := exists_ne p
  apply ex U O K u H D pins d hd e he
    ((exchange_rank hd rel (basis i) (detect i ne)).trans pins.valid.2.2.2)
  -- Add all unused coordinates to the sole possible agreeing list.
  let E := O \ ⋃ j, B j
  let C := fun j ↦ if j = p then B j ∪ E else B j
  have dis (j) : Disjoint (B j) E :=
    Set.disjoint_left.mpr fun _ hit out ↦ out.2 (Set.mem_iUnion.mpr ⟨j,hit⟩)
  refine ⟨C,?_,?_⟩
  · intro j k diff
    by_cases hj : j = p
    · have hk : k ≠ p := fun h ↦ diff (hj.trans h.symm)
      simp only [C,ite_eq_left hj,ite_eq_right hk,Set.disjoint_union_left]
      exact ⟨info.1 diff,(dis k).symm⟩
    by_cases hk : k = p
    · simp only [C,ite_eq_right hj,ite_eq_left hk,Set.disjoint_union_right]
      exact ⟨info.1 diff,dis j⟩
    simp only [C,ite_eq_right hj,ite_eq_right hk]
    exact info.1 diff
  intro j
  by_cases hj : j = p
  · rw [show C j = B j ∪ E from ite_eq_left hj]
    refine ⟨Set.union_subset (info.2 j).1 Set.sdiff_subset,
      detect_exchange rel ((basis j).1.more Set.subset_union_left) ?_⟩
    rintro ⟨y,hy,eq⟩
    exact exceptional ⟨y,hy,fun k hk ↦ eq k (.inr (.inr hk))⟩
  rw [show C j = B j from ite_eq_right hj]
  exact ⟨(info.2 j).1,detect j hj⟩

end GroupOptimization.GeneralDeltaIP.PairRepair
