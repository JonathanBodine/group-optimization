import GeneralDeltaChallenges.Paper3Strands

/-!
# Finite rank arithmetic and minors for Lemma 3.15
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Strand

open Function Rank
open scoped Classical


variable {E : Type} {U : Rank E} {S T X Y Z C D F A B P Q H J : Set E} {x y e : E}

@[simp] theorem empty_rank (U : Rank E) : U.rk ∅ = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using U.card ∅)

theorem Rank.one (U : Rank E) (e : E) : U.rk {e} ≤ 1 :=
  (U.card _).trans (by simp)

theorem Rank.add (U : Rank E) (S T : Set E) : U.rk (S ∪ T) ≤ U.rk S + U.rk T :=
  (Nat.le_add_right _ _).trans (U.submod _ _)

theorem Rank.insert_le (U : Rank E) (e : E) (S : Set E) :
    U.rk (insert e S) ≤ U.rk S + 1 := by
  rw [← Set.singleton_union,Set.union_comm]
  exact (U.add _ _).trans (Nat.add_le_add_left (U.one e) _)

theorem Rank.gain (U : Rank E) (C : Set E) (sub : S ⊆ T) :
    U.rk (T ∪ C) + U.rk S ≤ U.rk (S ∪ C) + U.rk T := by
  have h := U.submod (S ∪ C) T
  rw [Set.union_right_comm,Set.union_eq_self_of_subset_left sub] at h
  exact (Nat.add_le_add le_rfl (U.mono (Set.subset_inter Set.subset_union_left sub))).trans h

theorem Rank.ins (U : Rank E) (e : E) (sub : S ⊆ T) :
    U.rk (insert e T) + U.rk S ≤ U.rk (insert e S) + U.rk T := by
  simpa only [Set.union_singleton] using U.gain {e} sub

theorem Rank.span_union (h : S ⊆ T) (eq : U.rk S = U.rk T) (C : Set E) :
    U.rk (S ∪ C) = U.rk (T ∪ C) := by
  have lo := U.mono (Set.union_subset_union_left C h)
  have hi := U.gain C h
  omega

theorem Rank.union_lower (U : Rank E) (S T : Set E) :
    U.rk S ≤ U.rk (S ∪ T) := U.mono Set.subset_union_left

theorem Rank.pair (U : Rank E) (e f : E) : U.rk {e,f} ≤ 2 :=
  (U.insert_le _ _).trans (Nat.add_le_add_right (U.one _) _)

theorem Rank.add_sdiff (U : Rank E) (S T : Set E) : U.rk S ≤ U.rk (S \ T) + U.rk T :=
  (U.mono (show S ⊆ (S \ T) ∪ T by intro i hi; by_cases h : i ∈ T <;> tauto)).trans (U.add _ _)

/-- Contraction keeps the original index type. Contracted labels become loops. -/
def center (U : Rank E) (D : Set E) : Rank E where
  rk := contractRank U.rk D
  mono := fun _ _ h ↦ Nat.sub_le_sub_right (U.mono (Set.union_subset_union_left D h)) _
  card := fun S ↦ Nat.sub_le_iff_le_add.mpr ((U.add S D).trans (Nat.add_le_add_right (U.card S) _))
  submod := by
    intro X Y
    unfold contractRank
    have h := U.submod (X ∪ D) (Y ∪ D)
    rw [show X ∪ D ∪ (Y ∪ D) = X ∪ Y ∪ D by ext; simp; tauto,
      show (X ∪ D) ∩ (Y ∪ D) = X ∩ Y ∪ D by ext; simp; tauto] at h
    have a := U.mono (Set.subset_union_right : D ⊆ X ∪ Y ∪ D)
    have b := U.mono (Set.subset_union_right : D ⊆ X ∩ Y ∪ D)
    omega

theorem pin_rank (U : Rank E) (D S : Set E) :
    rk (center U D) S + U.rk D = U.rk (S ∪ D) :=
  Nat.sub_add_cancel (U.mono Set.subset_union_right)

theorem pin_le (U : Rank E) (D S : Set E) : rk (center U D) S ≤ U.rk S :=
  Nat.sub_le_iff_le_add.mpr (U.add S D)

theorem center_union (U : Rank E) (D S : Set E) :
    center (center U D) S = center U (S ∪ D) := by
  have eq : rk (center (center U D) S) = rk (center U (S ∪ D)) := by
    funext X
    have a := pin_rank (center U D) S X
    have b := pin_rank U D S
    have c := pin_rank U D (X ∪ S)
    have d := pin_rank U (S ∪ D) X
    rw [Set.union_assoc] at c
    omega
  exact (show ∀ A B : Rank E, rk A = rk B → A = B from by
    rintro ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ h
    cases h
    rfl) _ _ eq

theorem center_inside (U : Rank E) (h : D ⊆ S) :
    rk (center U D) S + U.rk D = U.rk S := by
  rw [pin_rank,Set.union_eq_self_of_subset_right h]

variable [Fintype E]

theorem Rank.step (U : Rank E) (h : S ⊆ T) :
    U.rk T + S.ncard ≤ U.rk S + T.ncard := by
  have size := Set.ncard_sdiff_add_ncard_of_subset h
  have le := (U.add_sdiff T S).trans (Nat.add_le_add_right (U.card _) _)
  omega

theorem Rank.independent (h : U.rk T = T.ncard) (sub : S ⊆ T) :
    U.rk S = S.ncard := by
  have := U.step sub
  exact le_antisymm (U.card S) (by omega)

theorem Rank.basis (U : Rank E) (S H : Set E) :
    ∃ J ⊆ H, U.rk (S ∪ J) = U.rk (S ∪ H) ∧ U.rk (S ∪ J) = U.rk S + J.ncard := by
  induction H, Set.toFinite H using Set.Finite.induction_on with
  | empty => exact ⟨∅,Set.Subset.rfl,rfl,by simp⟩
  | @insert e H fresh _ ih =>
    obtain ⟨J,sub,same,ind⟩ := ih
    by_cases eq : U.rk (S ∪ H) = U.rk (S ∪ insert e H)
    · exact ⟨J,sub.trans (Set.subset_insert _ _),same.trans eq,ind⟩
    have lo := U.mono (Set.union_subset_union_right S (Set.subset_insert e H))
    have hi : U.rk (S ∪ insert e H) ≤ U.rk (S ∪ H) + 1 := by
      rw [Set.union_insert]
      exact U.insert_le _ _
    have add := Rank.span_union (Set.union_subset_union_right S sub) same {e}
    simp only [Set.union_singleton,← Set.union_insert] at add
    have off : e ∉ J := fun h ↦ fresh (sub h)
    exact ⟨insert e J,Set.insert_subset_insert sub,add,by rw [Set.ncard_insert_of_notMem off]; omega⟩

theorem Rank.basis_inside (U : Rank E) (S : Set E) :
    ∃ J ⊆ S, J.ncard = U.rk S ∧ U.rk J = J.ncard := by
  obtain ⟨J,sub,eq,ind⟩ := U.basis ∅ S
  simp only [Set.empty_union,empty_rank,zero_add] at eq ind
  exact ⟨J,sub,ind.symm.trans eq,ind⟩

end Strand

end GroupOptimization.GeneralDeltaIP.Paper.S3
