import GeneralDeltaChallenges.MarkArms
import GroupOptimization.Digraph.Menger

/-! # A common sink for the capacity-one terminal set

Use the linkage-or-barrier form of directed Menger. A barrier gives
the forbidden separation directly, with a unit charge if the artificial
sink belongs to the separator.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.Routing

open DirectedPaths Finset Function
open scoped Classical

variable {ι V I : Type}

def graph (G : Ends ι V) (E : Set ι) (B T H : Set V) : Digraph (Option V) where
  Adj
    | some x, some y => x ∉ T ∪ H ∧ Near G E x y ∧ y ∉ B
    | some x, none => x ∈ H
    | none, _ => False

def sink (T : Set V) : Option V → Prop
  | some v => v ∈ T
  | none => True

variable [Fintype V] {G : Ends ι V} {E : Set ι} {B S T H : Set V}

theorem charge (D : Finset (Option V)) :
    {v | some v ∈ D}.ncard + (if decide (none ∈ D) then 1 else 0) ≤ D.card := by
  let X := {v | some v ∈ D}
  have sub : some '' X ⊆ (D : Set (Option V)) := by
    rintro _ ⟨v,hv,rfl⟩
    exact hv
  have card := Set.ncard_image_of_injective X (show Injective some from fun _ _ ↦ Option.some.inj)
  by_cases h : none ∈ D
  · have strict : some '' X ⊂ (D : Set (Option V)) :=
      ⟨sub,fun rev ↦ by obtain ⟨_,_,eq⟩ := rev h; cases eq⟩
    have lt := Set.ncard_lt_ncard strict
    rw [card,Set.ncard_coe_finset] at lt
    simpa [h,X] using Nat.succ_le_of_lt lt
  have le := Set.ncard_le_ncard sub
  rw [card,Set.ncard_coe_finset] at le
  simpa [h,X] using le

noncomputable def sources (S : Set V) : Finset (Option V) := (some '' S).toFinset

theorem coe_sources (S : Set V) : (sources S : Set (Option V)) = some '' S := by
  simp [sources]

theorem link {k : ℕ} (away : Disjoint S B) (escape : Escape G E B S T H k) :
    ∃ L : Linkage (graph G E B T H) k,
      L.starts ⊆ sources S ∧ L.ends ⊆ {z | sink T z}.toFinset := by
  rcases linkage_or_barrier (graph G E B T H) (some '' S).toFinset
      {z | sink T z}.toFinset k with found | ⟨A,C,start,stop,_,step,small⟩
  · exact found
  let X := {v | some v ∈ C \ A}
  let R := {v | some v ∈ A ∧ v ∉ B}
  have end_off (z) (hz : sink T z) : z ∉ A :=
    fun ha ↦ disjoint_left.mp stop ha (Set.mem_toFinset.mpr hz)
  have off : Disjoint R T :=
    Set.disjoint_left.mpr fun v hv ht ↦ end_off (some v) ht hv.1
  have inside (v) (hc : some v ∈ C) (miss : v ∉ X) : some v ∈ A :=
    by_contra fun h ↦ miss (mem_sdiff.mpr ⟨hc,h⟩)
  refine (escape X R (decide (none ∈ C \ A)) ((charge _).trans_lt small)
    ?_ ?_ off ?_ ?_).elim
  · rintro v ⟨hs,hx⟩
    exact ⟨inside v (start (Set.mem_toFinset.mpr ⟨v,hs,rfl⟩)) hx,Set.disjoint_left.mp away hs⟩
  · refine Set.disjoint_left.mpr ?_
    rintro v ⟨ha,hb⟩ (bad|cut)
    · exact hb bad
    exact (mem_sdiff.mp cut).2 ha
  · intro keep
    refine Set.disjoint_left.mpr fun v hv hh ↦ ?_
    have gone : none ∈ C \ A :=
      mem_sdiff.mpr ⟨step _ hv.1 none hh,end_off none trivial⟩
    simp [gone] at keep
  rintro u ⟨hu,hh⟩ v edge safe
  have ok : u ∉ T ∪ H := fun h ↦ h.elim (Set.disjoint_left.mp off hu) hh
  have hb : v ∉ B := fun h ↦ safe (.inl h)
  exact ⟨inside v (step _ hu.1 (some v) ⟨ok,edge,hb⟩) (fun h ↦ safe (.inr h)),hb⟩

theorem indexed [Fintype I] {s : I → V} (inj : Injective s)
    (away : Disjoint (Set.range s) B)
    (escape : Escape G E B (Set.range s) T H (Fintype.card I)) :
    ∃ P : I → DirPath (graph G E B T H),
      (∀ i, (P i).start = some (s i) ∧ sink T (P i).finish) ∧
        Pairwise fun i j ↦ (P i).verts.Disjoint (P j).verts := by
  obtain ⟨L,start,stop⟩ := link away escape
  have size : (sources (Set.range s)).card = Fintype.card I := by
    rw [← Set.ncard_coe_finset,coe_sources,Set.ncard_image_of_injective _ (fun _ _ ↦ Option.some.inj),
      Set.ncard_range_of_injective inj,Nat.card_eq_fintype_card]
  have all := eq_of_subset_of_card_le start (size.trans L.card_starts.symm).le
  have pick (i) : ∃ j, (L.paths j).start = some (s i) := by
    have hi : some (s i) ∈ L.starts := by
      rw [all,← Finset.mem_coe,coe_sources]
      exact ⟨_,Set.mem_range_self i,rfl⟩
    obtain ⟨j,_,eq⟩ := mem_image.mp hi
    exact ⟨j,eq⟩
  choose f hf using pick
  refine ⟨fun i ↦ L.paths (f i),fun i ↦ ⟨hf i,Set.mem_toFinset.mp
    (stop (mem_image_of_mem _ (mem_univ (f i))))⟩,?_⟩
  intro i j ne
  exact L.disjoint (show f i ≠ f j from fun eq ↦ ne (inj (Option.some.inj
    ((hf i).symm.trans (eq.symm ▸ hf j)))))

end GroupOptimization.GeneralDeltaIP.Mark.Routing
