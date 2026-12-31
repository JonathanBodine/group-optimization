import GeneralDeltaChallenges.GridBipartite
import GeneralDeltaIP.GridMasks.Basic

/-! # Labels used by a family of tests

Restricting the circuits only removes tests, so a single choice of masks
works on every subfamily. An ordered pair uses at most c columns.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

variable {E : Type} {P Q : Set (Set E)} {U : Space E} {Y I J : Set E}
    {M : E → Set E} {L : Set E × Set E → Set E} {c : ℕ}

theorem used_mono (L : Set E × Set E → Set E) (sub : Q ⊆ P) : used L Q ⊆ used L P :=
  Set.sUnion_mono (Set.image_mono (fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩))

variable [Fintype E]

theorem Describes.subset (h : Describes U Y I M) (sub : J ⊆ I) : Describes U Y J M :=
  fun _ m ↦ h _ (sub m)

theorem Assigned.describe (a : Assigned U Y (tests P) L c) :
    ∃ M, Describes U Y (used L P) M := by
  apply columnMasks
  · apply Set.disjoint_left.mpr
    rintro e ey ⟨_,⟨q,hq,rfl⟩,he⟩
    exact Set.disjoint_left.mp (a.cols q hq).off ey he
  rintro e ⟨_,⟨q,hq,rfl⟩,he⟩
  exact (a.cols q hq).span he

namespace Masks

theorem size (a : Assigned U Y (tests P) L c) (K : Set (Set E × Set E))
    (sub : K ⊆ tests P) : (⋃₀ (L '' K)).ncard ≤ K.ncard * c := by
  induction K, K.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert q S fresh _ ih =>
    rw [Set.image_insert_eq, Set.sUnion_insert,Set.ncard_insert_of_notMem fresh,
      Nat.succ_mul,Nat.add_comm _ c]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add
      (a.size q (sub (Set.mem_insert _ _))).le (ih ((Set.subset_insert _ _).trans sub)))

theorem used_bound {m : ℕ} (a : Assigned U Y (tests P) L c) (sub : Q ⊆ P)
    (few : Q.ncard ≤ m) : (used L Q).ncard ≤ (m*m)*c := by
  have inc : tests Q ⊆ tests P := fun _ p ↦ ⟨sub p.1,sub p.2.1,p.2.2⟩
  have pairs : tests Q ⊆ Q ×ˢ Q := fun _ p ↦ ⟨p.1,p.2.1⟩
  refine (size a _ inc).trans (Nat.mul_le_mul_right _ ((Set.ncard_le_ncard pairs).trans ?_))
  rw [Set.ncard_prod]
  exact Nat.mul_le_mul few few

end Masks

end GroupOptimization.GeneralDeltaIP.Grid
