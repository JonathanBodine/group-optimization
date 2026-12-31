import GeneralDeltaIP.MarkRound.Width

/-! # Rounding the marked edge sets of a network

Process the disjoint triples in any order. Each step preserves all other
edge memberships, and hence the vote of each unprocessed triple.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset
open scoped Classical

namespace RoundingEdges

variable {ι C V : Type} [Fintype C] {G : Ends ι V} {cog : Bool}
    {e : C → Fin 3 → ι} {a : C → Fin 3 → V} {S : Set ι} {M : Finset C}

theorem marked (sep : Separated e univ) (S : Set ι) {c : C} (hc : c ∈ M) (j : Fin 3) :
    e c j ∈ rounded e M S ↔ votes (e c) S := by
  refine ⟨?_,fun vote ↦ .inl ⟨c,hc,Set.mem_range_self _,vote⟩⟩
  rintro (⟨d,_,⟨i,eq⟩,vote⟩ | ⟨off,_⟩)
  · have same : d = c := by_contra fun ne ↦ sep _ (mem_univ _) _ (mem_univ _) ne i j eq
    exact same ▸ vote
  exact (off c hc (Set.mem_range_self _)).elim

theorem unprocessed (sep : Separated e univ) (S : Set ι) {c : C} (hc : c ∉ M) (j : Fin 3) :
    e c j ∈ rounded e M S ↔ e c j ∈ S := by
  have off (d) (hd : d ∈ M) : e c j ∉ Set.range (e d) := by
    rintro ⟨i,eq⟩
    exact sep d (mem_univ _) c (mem_univ _) (fun same ↦ hc (same ▸ hd)) i j eq
  refine ⟨?_,fun h ↦ .inr ⟨off,h⟩⟩
  rintro (⟨d,hd,mem,_⟩ | ⟨_,h⟩)
  · exact (off d hd mem).elim
  exact h

omit [Fintype C] in
theorem unchanged {c : C} (i : ι) (hi : i ∉ Set.range (e c)) :
    i ∈ rounded e (insert c M) S ↔ i ∈ rounded e M S := by
  simp [rounded,-Set.mem_range,hi]

theorem width_le [Fintype V] (sep : Separated e univ) (form : ∀ c, Form G cog (e c) (a c))
    (M : Finset C) (S : Set ι) : width G (rounded e M S) ≤ width G S := by
  induction M using Finset.induction_on with
  | empty => simp [rounded]
  | @insert c M hc ih =>
    apply le_trans _ ih
    refine step (form c) ?_ (unchanged (c := c))
    intro j
    rw [marked sep S (mem_insert_self c M)]
    simp only [votes,unprocessed sep S hc]

theorem preserve {R : Set ι} (sub : R ⊆ S) (clean : Clean e univ R) :
    R ⊆ rounded e univ S := by
  intro i hi
  by_cases hit : ∃ c, i ∈ Set.range (e c)
  · obtain ⟨c,j,rfl⟩ := hit
    have vote := (clean c (mem_univ _) j).mp hi
    have mem : c ∈ Selection.marks e R := mem_filter.mpr ⟨mem_univ _,vote⟩
    exact .inl ⟨c,mem_univ _,Set.mem_range_self _,(mem_filter.mp (Selection.mono e sub mem)).2⟩
  exact .inr ⟨fun c _ mem ↦ hit ⟨c,mem⟩,sub hi⟩

end RoundingEdges

theorem roundBoundary : RoundBoundary := by
  intro ι C V _ _ _ G cog e a S net T
  have marked (c : C) (j : Fin 3) : e c j ∈ T ↔ votes (e c) S :=
    RoundingEdges.marked net.separate S (mem_univ _) j
  have same (c) := Thinning.votes_iff (marked c)
  exact ⟨fun c _ j ↦ (marked c j).trans (same c).symm,
    Thinning.side_eq (fun c _ ↦ same c),RoundingEdges.width_le net.separate net.form _ _,
    fun _ sub clean ↦ RoundingEdges.preserve sub clean⟩

end GroupOptimization.GeneralDeltaIP.Mark
