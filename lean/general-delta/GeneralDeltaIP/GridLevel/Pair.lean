import GeneralDeltaChallenges.GridBlocks
import GeneralDeltaIP.GridSelect.Dual
import GeneralDeltaIP.GridOrdered.Basic

/-! # Pairing circuits of positive overlap

The two parts have additive ranks after pinning. In the original space
a full block gains one rank, enough to make every proper subset of the
pair independent but insufficient to make their union independent.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid.Blocks

open Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {A C D : Set E} {P : Set (Set E)}

private theorem restore (U : Space E) (A S : Set E) :
    rk U S = rk (center U A) S + overlap U A S := by
  have pin := Outside.pin_rank U A S
  rw [Set.union_comm] at pin
  have := Capacity.subadd U A S
  unfold overlap
  omega

private theorem additive (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    {X Y : Set E} (sx : X ⊆ C) (sy : Y ⊆ D) :
    rk (center U A) (X ∪ Y) = rk (center U A) X + rk (center U A) Y := by
  apply (overlap_zero_iff _ _ _).mp
  have sub : D ⊆ ⋃₀ (P \ {C}) := Set.subset_sUnion_of_mem ⟨d,ne.symm⟩
  exact Nat.eq_zero_of_le_zero ((overlap_mono _ sx (sy.trans sub)).trans_eq (h.skew C c))

/-- If the second block is incomplete, the union is independent. -/
private theorem partial_rank (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) {S : Set E} (sub : S ⊆ C ∪ D) (miss : ¬ D ⊆ S) :
    rk U S = S.ncard := by
  have left : rk U (S ∩ C) = (S ∩ C).ncard := by
    rcases eq_or_ne (S ∩ C) C with eq | neq
    · rw [eq, restore U A C, hc, (h.circuit C c).card_eq]
    have strict : S ∩ C ⊂ C := Set.ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_right,neq⟩
    have := (h.circuit C c).minimal _ strict
    have := restore U A (S ∩ C)
    have := Capacity.card U (S ∩ C)
    omega
  have right := (h.circuit D d).minimal (S ∩ D)
    ⟨Set.inter_subset_right,fun le ↦ miss (le.trans Set.inter_subset_left)⟩
  have dis : Disjoint (S ∩ C) (S ∩ D) :=
    (h.apart C c D d ne).mono Set.inter_subset_right Set.inter_subset_right
  have split : S ∩ C ∪ S ∩ D = S := by
    rw [← Set.inter_union_distrib_left,Set.inter_eq_self_of_subset_left sub]
  have sum := h.additive c d ne (X := S ∩ C) (Y := S ∩ D)
    Set.inter_subset_right Set.inter_subset_right
  have count := Set.ncard_union_eq dis
  rw [split] at sum count
  have := restore U A (S ∩ C)
  have := restore U A S
  have := overlap_mono U (Set.Subset.rfl (s := A)) (Set.inter_subset_left (s := S) (t := C))
  have := Capacity.card U S
  omega

theorem pair_pos (h : Blocks U A P) (c : C ∈ P) (d : D ∈ P) (ne : C ≠ D)
    (hc : overlap U A C = 1) (hd : overlap U A D = 1) : Circuit U (C ∪ D) := by
  constructor
  · have sub : C ∪ D ⊆ ⋃₀ P :=
      Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
    have cost := (overlap_mono U Set.Subset.rfl sub).trans h.price
    rw [restore U A, h.additive c d ne Set.Subset.rfl Set.Subset.rfl,
      Set.ncard_union_eq (h.apart C c D d ne), (h.circuit C c).card_eq, (h.circuit D d).card_eq]
    omega
  intro S ss
  by_cases full : D ⊆ S
  · exact h.partial_rank d c ne.symm hd (ss.1.trans (Set.union_comm _ _).subset)
      (fun le ↦ ss.2 (Set.union_subset le full))
  exact h.partial_rank c d ne hc ss.1 full

end GroupOptimization.GeneralDeltaIP.Grid.Blocks
