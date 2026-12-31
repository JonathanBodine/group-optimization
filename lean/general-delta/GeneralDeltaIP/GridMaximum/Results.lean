import GeneralDeltaChallenges.GridConnect
import GeneralDeltaIP.MarkLink.Results
import GeneralDeltaIP.MarkOrder.Results

/-! # An independent set attaining a prescribed connectivity

Choose a smallest set of pins witnessing the linking inequality. Replacing
it by a basis over either terminal set preserves the inequality, since the
other terminal rank decreases by at most the loss in the rank of the pins.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Mark Block Relations Module
open scoped Classical

namespace Maximum

variable {E : Type} [Fintype E] {U : Space E} {S T H J : Set E} {k : ℕ}

/-- Select a basis of the added labels relative to a given set. -/
theorem basis (U : Space E) (S H : Set E) :
    ∃ J ⊆ H, rk U (S ∪ J) = rk U (S ∪ H) ∧ rk U (S ∪ J) = rk U S + J.ncard := by
  induction H, Set.toFinite H using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,rfl,by simp⟩
  | @insert e H fresh _ ih =>
    obtain ⟨J,sub,same,ind⟩ := ih
    by_cases eq : rk U (S ∪ H) = rk U (S ∪ insert e H)
    · exact ⟨J,sub.trans (Set.subset_insert _ _),same.trans eq,ind⟩
    have lo := Linking.mono U (show S ∪ H ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.subset_insert e H))
    have hi : rk U (S ∪ insert e H) ≤ rk U (S ∪ H) + 1 := by
      rw [Set.union_insert]
      exact Saturation.finrank_project_insert_le U _ _
    let A := S ∪ insert e J
    have un : A ∪ (S ∪ H) = S ∪ insert e H := by
      ext x
      have h := @sub x
      simp only [A,Set.mem_union,Set.mem_insert_iff]
      tauto
    have inside : S ∪ J ⊆ A ∩ (S ∪ H) :=
      Set.subset_inter (Set.union_subset_union_right _ (Set.subset_insert e J))
        (Set.union_subset_union_right _ sub)
    have order : rk U (A ∪ (S ∪ H)) + rk U (A ∩ (S ∪ H)) ≤ rk U A + rk U (S ∪ H) :=
      finrank_project_submodular U _ _
    rw [un] at order
    have low := Linking.mono U inside
    have high := Linking.mono U (show A ⊆ S ∪ insert e H from
      Set.union_subset_union_right _ (Set.insert_subset_insert sub))
    have off : e ∉ J := fun h ↦ fresh (sub h)
    refine ⟨insert e J,Set.insert_subset_insert sub,?_,?_⟩
    · change rk U A = _
      omega
    rw [Set.ncard_insert_of_notMem off]
    change rk U A = _
    omega

def Attains (U : Space E) (S T H : Set E) (k : ℕ) : Prop :=
  k + rk U H + rk U (S ∪ T ∪ H) ≤ rk U (S ∪ H) + rk U (T ∪ H)

omit [Fintype E] in
theorem Attains.swap (ok : Attains U S T H k) : Attains U T S H k := by
  unfold Attains at *
  rw [Set.union_comm T S,add_comm (rk U (T ∪ H))]
  exact ok

theorem Attains.restrict (ok : Attains U S T H k) (sub : J ⊆ H)
    (same : rk U (S ∪ J) = rk U (S ∪ H)) : Attains U S T J k := by
  have bound : rk U (T ∪ J ∪ H) + rk U ((T ∪ J) ∩ H) ≤ rk U (T ∪ J) + rk U H :=
    finrank_project_submodular U _ _
  rw [Set.union_assoc,Set.union_eq_self_of_subset_left sub] at bound
  have pins := Linking.mono U (Set.subset_inter (show J ⊆ T ∪ J from Set.subset_union_right) sub)
  have all := Linking.mono U (Set.union_subset_union_right (S ∪ T) sub)
  unfold Attains at *
  omega

theorem additive (ok : Attains U S T H k)
    (least : ∀ J ⊆ H, Attains U S T J k → H.ncard ≤ J.ncard) :
    rk U (S ∪ H) = rk U S + H.ncard := by
  obtain ⟨J,sub,same,ind⟩ := basis U S H
  have eq := Set.eq_of_subset_of_ncard_le sub (least J sub (ok.restrict sub same))
  exact eq ▸ ind

end Maximum

theorem maximumLink : MaximumLink := by
  intro E _ U S T k dis con
  obtain ⟨H,off,ok⟩ := Mark.link U Tᶜ S k (fun _ h ↦ Set.disjoint_left.mp dis h)
    (fun A sub out ↦ con A sub (Set.disjoint_left.mpr fun _ h ↦ out h))
  unfold Holds at ok
  rw [compl_compl] at ok
  let F := {J : Set E | J ⊆ H ∧ Maximum.Attains U S T J k}
  have start : H ∈ F := ⟨Set.Subset.rfl,ok⟩
  obtain ⟨J,⟨sub,att⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite ⟨_,start⟩
  have left := Maximum.additive att (fun I h m ↦ least _ ⟨h.trans sub,m⟩)
  have right := Maximum.additive att.swap (fun I h m ↦ least _ ⟨h.trans sub,m.swap⟩)
  have away : Disjoint (S ∪ T) J := by
    apply Set.disjoint_left.mpr
    intro x h hx
    exact h.elim (off (sub hx)).2 (off (sub hx)).1
  have bound : rk U (S ∪ J) + rk U (S ∩ J) ≤ rk U S + rk U J :=
    finrank_project_submodular U _ _
  have card : rk U J ≤ J.ncard := by
    rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_pi (R := ZMod 2)]
    exact (project U J).finrank_le
  refine ⟨J,⟨away,by omega,left,right⟩,?_⟩
  have l := Outside.pin_rank U J S
  have r := Outside.pin_rank U J T
  have all := Outside.pin_rank U J (S ∪ T)
  unfold Maximum.Attains at att
  unfold capacity overlap
  omega

end GroupOptimization.GeneralDeltaIP.Grid
