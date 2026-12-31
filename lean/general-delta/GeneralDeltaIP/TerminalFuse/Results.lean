import GeneralDeltaChallenges.TerminalSlack

/-! # Deleting an arc or identifying its ends

If identification loses slack on a set, both endpoints belong to its
original neighborhood. Compare this neighborhood with the reduced one
on a witness to failed deletion. Their union still covers the required
neighbors, and their intersection contains the loop even for disjoint
witnesses.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminal

open scoped Classical

variable {V : Type} [Fintype V] {U S T : Set V} {N : V → Set V} {u v : V}

private theorem failed_fusion (sl : Slack U N) (sub : S ⊆ U) (ne : S.Nonempty)
    (bad : (hood (Fuse N u v) S).ncard ≤ S.ncard) :
    (hood N S).ncard ≤ S.ncard + 1 ∧ u ∈ hood N S ∧ v ∈ hood N S := by
  have moves (y) (hy : y ∈ hood N S) : shift u v y ∈ hood (Fuse N u v) S := by
    obtain ⟨x,hx,hit⟩ := hy
    refine ⟨x,hx,y,?_,rfl⟩
    split
    · exact .inl hit
    exact hit
  have incl : hood N S ⊆ insert u (hood (Fuse N u v) S) := by
    intro y hy
    by_cases eq : y = u
    · exact .inl eq
    exact .inr (by simpa [shift,eq] using moves y hy)
  have le := (Set.ncard_insert_le u (hood (Fuse N u v) S)).trans (Nat.add_le_add_right bad 1)
  have eq := Set.eq_of_subset_of_ncard_le incl (le.trans (sl S sub ne))
  have hu := eq.symm.subset (Set.mem_insert u _)
  have hv : v ∈ hood (Fuse N u v) S := by simpa [shift] using moves u hu
  exact ⟨(Set.ncard_le_ncard incl).trans le,hu,eq.symm.subset (.inr hv)⟩

private theorem failed_deletion (sl : Slack U N) (sub : T ⊆ U) (ne : T.Nonempty)
    (loop : u ∈ N u) (uv : u ≠ v) (bad : (hood (CutArc N u v) T).ncard ≤ T.ncard) :
    u ∈ hood (CutArc N u v) T := by
  have inside : u ∈ T := by
    by_contra out
    have incl : hood N T ⊆ hood (CutArc N u v) T := by
      rintro y ⟨x,hx,hit⟩
      have neq : x ≠ u := by rintro rfl; exact out hx
      exact ⟨x,hx,by simpa [CutArc,neq] using hit⟩
    exact Nat.not_succ_le_self _ ((sl T sub ne).trans ((Set.ncard_le_ncard incl).trans bad))
  exact ⟨u,inside,by simp [CutArc,loop,uv]⟩

theorem cutFuse : CutFuse := by
  intro V _ U N u v sl _ loop _ uv
  by_contra! lost
  unfold Slack at lost
  push Not at lost
  obtain ⟨⟨T,t,nt,bt⟩,⟨S,s,ns,bs⟩⟩ := lost
  have sub : S ⊆ U := s.trans Set.sdiff_subset
  have cut : (hood (CutArc N u v) T).ncard ≤ T.ncard := by omega
  have ut := failed_deletion sl t nt loop uv cut
  obtain ⟨bound,us,vs⟩ := failed_fusion (u := u) (v := v) sl sub ns (by omega)
  have join : hood N (S ∪ T) ⊆ hood N S ∪ hood (CutArc N u v) T := by
    rintro y ⟨x,hx|hx,hit⟩
    · exact .inl ⟨x,hx,hit⟩
    by_cases eq : y = v
    · exact .inl (eq.symm ▸ vs)
    refine .inr ⟨x,hx,?_⟩
    unfold CutArc
    split
    · exact ⟨hit,eq⟩
    exact hit
  have upper := (sl _ (Set.union_subset sub t) ns.inl).trans (Set.ncard_le_ncard join)
  have lower : (S ∩ T).ncard + 1 ≤ (hood N S ∩ hood (CutArc N u v) T).ncard := by
    rcases (S ∩ T).eq_empty_or_nonempty with empty|nonempty
    · rw [empty,Set.ncard_empty]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨u,us,ut⟩
    refine (sl _ (Set.inter_subset_left.trans sub) nonempty).trans (Set.ncard_le_ncard ?_)
    rintro y ⟨x,⟨hx,tx⟩,hit⟩
    have neq : x ≠ u := (s hx).2
    exact ⟨⟨x,hx,hit⟩,x,tx,by simpa [CutArc,neq] using hit⟩
  have sources := Set.ncard_union_add_ncard_inter S T
  have targets := Set.ncard_union_add_ncard_inter (hood N S) (hood (CutArc N u v) T)
  omega

end GroupOptimization.GeneralDeltaIP.Terminal
