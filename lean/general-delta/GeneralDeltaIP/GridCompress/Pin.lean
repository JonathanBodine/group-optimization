import GeneralDeltaChallenges.GridCircuit
import GeneralDeltaIP.GridBase.Basic

/-! # Compressing the interface by pinning

Extend the second shore by independent labels in the first. The overlap
bound implies that at most one additional label is needed to span the
first shore.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Compression

open Mark Relations Block

variable {E : Type} [Fintype E] {U : Space E} {A B I : Set E} {f : E}

theorem choose_mark (ne : A.Nonempty) (small : overlap U A B ≤ 1) :
    ∃ I ⊆ A, ∃ f ∈ A, rk U (B ∪ I) = rk U B + rk U I ∧ rk U (insert f I) = rk U A := by
  obtain ⟨I,sub,_,eq,ind⟩ := rank_extend U B A
  have free := Capacity.card U I
  have bd := Capacity.subadd U B I
  rw [Set.union_comm B A] at eq
  unfold overlap at small
  obtain ⟨J,js,_,span,dim⟩ := rank_extend U I A
  rw [Set.union_eq_self_of_subset_left sub] at span
  have one : J.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨f,hf,only⟩ : ∃ f ∈ A, J ⊆ {f} := by
    rcases J.eq_empty_or_nonempty with rfl | ⟨f,hf⟩
    · exact ⟨ne.choose,ne.choose_spec,Set.empty_subset _⟩
    exact ⟨f,js hf,fun _ hi ↦ one hi hf⟩
  refine ⟨I,sub,f,hf,by omega,le_antisymm (Linking.mono U (Set.insert_subset hf sub)) ?_⟩
  rw [← span]
  exact Linking.mono U (Set.union_subset (Set.subset_insert _ _)
    (only.trans (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))))

theorem pin_keep (ind : rk U (B ∪ I) = rk U B + rk U I) {X : Set E} (sub : X ⊆ B) :
    rk (center U I) X = rk U X := by
  have := rank_gain U I sub
  have := Capacity.subadd U X I
  have := Outside.pin_rank U I X
  omega

theorem pin_read (sub : I ⊆ A) (hf : f ∈ A) (span : rk U (insert f I) = rk U A)
    (Y : Set E) : rk (center U I) (insert f Y) + rk U I = rk U (A ∪ Y) := by
  rw [Outside.pin_rank, Set.insert_union, Set.union_comm Y, ← Set.insert_union]
  have incl := Set.insert_subset hf sub
  have := rank_gain U Y incl
  exact le_antisymm (Linking.mono U (Set.union_subset_union_left Y incl)) (by omega)

end GroupOptimization.GeneralDeltaIP.Grid.Compression
