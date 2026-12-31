import GeneralDeltaChallenges.MarkRound
import GeneralDeltaIP.MarkPool.Basic

/-! # Moving a split marked triple to its majority shore

Two triangle edges already touch the entire triangle. Completing a star
may add a leaf, but then removes its center from the opposite shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Mark.RoundingEdges

open GraphReduction Selection
open scoped Classical

variable {ι V : Type} {G : Ends ι V} {S T : Set ι}
    {r : Fin 3 → ι} {a : Fin 3 → V} {cog : Bool}

theorem touches_mono (G : Ends ι V) (h : S ⊆ T) : touches G S ⊆ touches G T := by
  rintro v ⟨i,hi,inc⟩
  exact ⟨i,h hi,inc⟩

theorem endpoints {i : ι} {u v : V} (meet : Meets G i u v) (hi : i ∈ S) :
    u ∈ touches G S ∧ v ∈ touches G S := by
  rcases meet with ⟨p,q⟩ | ⟨p,q⟩
  · exact ⟨⟨i,hi,.inl p⟩,⟨i,hi,.inr q⟩⟩
  exact ⟨⟨i,hi,.inr q⟩,⟨i,hi,.inl p⟩⟩

theorem cycle (h : IsCycle G r a) (vote : votes r S) :
    touches G (S ∪ Set.range r) ⊆ touches G S := by
  obtain ⟨_,p,q,t⟩ := h
  have all : a 0 ∈ touches G S ∧ a 1 ∈ touches G S ∧ a 2 ∈ touches G S := by
    rcases vote with ⟨i,j⟩ | ⟨i,k⟩ | ⟨j,k⟩
    · exact ⟨(endpoints p i).1,(endpoints p i).2,(endpoints q j).2⟩
    · exact ⟨(endpoints p i).1,endpoints t k⟩
    exact ⟨(endpoints q j).1,endpoints t k⟩
  rw [touches_union]
  refine Set.union_subset Set.Subset.rfl ?_
  rintro v ⟨_,⟨i,rfl⟩,inc⟩
  fin_cases i
  · exact (incident_pair p inc).elim (fun eq ↦ eq.symm ▸ all.1) (fun eq ↦ eq.symm ▸ all.2.1)
  · exact (incident_pair q inc).elim (fun eq ↦ eq.symm ▸ all.1) (fun eq ↦ eq.symm ▸ all.2.2)
  exact (incident_pair t inc).elim (fun eq ↦ eq.symm ▸ all.2.1) (fun eq ↦ eq.symm ▸ all.2.2)

theorem missing (vote : votes r S) {j : Fin 3} (out : r j ∉ S) :
    ∀ i, r i ∉ S → i = j := by
  intro i hi
  unfold votes at vote
  fin_cases i <;> fin_cases j <;> grind

variable [Fintype V]

theorem star {u : V} (h : IsStar G r u a) (vote : votes r S)
    {j : Fin 3} (out : r j ∉ S) :
    width G (S ∪ Set.range r) ≤ width G S := by
  obtain ⟨_,_,meet,only⟩ := h
  have center : u ∈ touches G S := by
    rcases vote with ⟨hi,_⟩ | ⟨hi,_⟩ | ⟨hi,_⟩
    · exact (endpoints (meet 0) hi).1
    · exact (endpoints (meet 0) hi).1
    exact (endpoints (meet 1) hi).1
  have sub : touches G (S ∪ Set.range r) ⊆ insert (a j) (touches G S) := by
    rintro v ⟨i,hi|⟨k,rfl⟩,inc⟩
    · exact .inr ⟨i,hi,inc⟩
    by_cases mem : r k ∈ S
    · exact .inr ⟨r k,mem,inc⟩
    rw [missing vote out k mem] at inc
    rcases incident_pair (meet j) inc with rfl | eq
    · exact .inr center
    exact .inl eq
  have strict : touches G (S ∪ Set.range r)ᶜ ⊂ touches G Sᶜ := by
    refine ⟨touches_mono G (Set.compl_subset_compl.mpr Set.subset_union_left),fun back ↦ ?_⟩
    obtain ⟨i,hi,inc⟩ := back ((endpoints (meet j) (show r j ∈ Sᶜ from out)).1)
    exact hi (.inr (only i inc))
  have := (Set.ncard_le_ncard sub).trans (Set.ncard_insert_le _ _)
  have := Set.ncard_lt_ncard strict
  have := width_count G S
  have := width_count G (S ∪ Set.range r)
  omega

theorem add (h : Form G cog r a) (vote : votes r S) :
    width G (S ∪ Set.range r) ≤ width G S := by
  by_cases all : Set.range r ⊆ S
  · rw [Set.union_eq_self_of_subset_right all]
  obtain ⟨_,⟨j,rfl⟩,out⟩ := Set.not_subset.mp all
  unfold Form at h
  split at h
  · obtain ⟨u,hu⟩ := h
    exact star hu vote out
  have back : (S ∪ Set.range r)ᶜ ⊆ Sᶜ := Set.compl_subset_compl.mpr Set.subset_union_left
  exact Set.ncard_le_ncard (Set.inter_subset_inter (cycle h vote) (touches_mono G back))

omit [Fintype V] in
theorem compl (G : Ends ι V) (S : Set ι) : width G Sᶜ = width G S := by
  rw [width,width,border,border,compl_compl,Set.inter_comm]

theorem step (h : Form G cog r a) (marked : ∀ j, r j ∈ T ↔ votes r S)
    (rest : ∀ i ∉ Set.range r, i ∈ T ↔ i ∈ S) : width G T ≤ width G S := by
  by_cases vote : votes r S
  · have eq : T = S ∪ Set.range r := by
      ext i
      by_cases hi : i ∈ Set.range r
      · obtain ⟨j,rfl⟩ := hi
        exact iff_of_true ((marked j).mpr vote) (.inr (Set.mem_range_self j))
      simp [hi,rest i hi]
    rw [eq]
    exact add h vote
  have eq : Tᶜ = Sᶜ ∪ Set.range r := by
    ext i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨j,rfl⟩ := hi
      exact iff_of_true (fun ht ↦ vote ((marked j).mp ht)) (.inr (Set.mem_range_self j))
    simp [hi,rest i hi]
  rw [← compl G T,← compl G S,eq]
  exact add h ((Thinning.votes_compl r S).mpr vote)

end GroupOptimization.GeneralDeltaIP.Mark.RoundingEdges
