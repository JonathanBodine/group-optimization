import GeneralDeltaChallenges.GridOrdered
import GeneralDeltaIP.GridBase.Basic

/-! # Rank and interval identities for circuit lists -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} {C : ℕ → Set E} {i j a b c d : ℕ}

theorem band_subset (ha : a ≤ c) (hb : d ≤ b) : band C c d ⊆ band C a b := by
  rintro x ⟨k,hk,hk',hx⟩
  exact ⟨k,ha.trans hk,hk'.trans_le hb,hx⟩

theorem in_band (ha : a ≤ i) (hb : i < b) : C i ⊆ band C a b :=
  fun _ hx ↦ ⟨i,ha,hb,hx⟩

theorem band_nil (C : ℕ → Set E) (h : b ≤ a) : band C a b = ∅ := by
  ext x
  simp only [band,Set.mem_ofPred_eq,Set.notMem_empty,iff_false]
  rintro ⟨k,_,_,_⟩
  omega

theorem band_join (C : ℕ → Set E) (ab : a ≤ b) (bc : b ≤ c) :
    band C a b ∪ band C b c = band C a c := by
  refine Set.Subset.antisymm (Set.union_subset (band_subset le_rfl bc)
    (band_subset ab le_rfl)) ?_
  rintro x ⟨k,hk,hk',hx⟩
  rcases lt_or_ge k b with h|h
  · exact Or.inl ⟨k,hk,h,hx⟩
  · exact Or.inr ⟨k,h,hk',hx⟩

variable {U : Space E} {S T X Y : Set E}

theorem overlap_comm (U : Space E) (S T : Set E) : overlap U S T = overlap U T S := by
  rw [overlap,overlap,add_comm,Set.union_comm]

variable [Fintype E]

theorem overlap_right (U : Space E) (S T : Set E) : overlap U S T ≤ rk U T := by
  have := Linking.mono U (show S ⊆ S ∪ T from Set.subset_union_left)
  unfold overlap
  omega

theorem overlap_mono (U : Space E) (s : S ⊆ X) (t : T ⊆ Y) :
    overlap U S T ≤ overlap U X Y := by
  apply (Capacity.mono_left U _ s).trans
  rw [overlap_comm,overlap_comm U X Y]
  exact Capacity.mono_left U _ t

theorem overlap_pin (U : Space E) (X Y S : Set E) :
    overlap (center U S) X Y + overlap U S Y = overlap U (S ∪ X) Y := by
  have p := Outside.pin_rank U S X
  have q := Outside.pin_rank U S Y
  have r := Outside.pin_rank U S (X ∪ Y)
  rw [Set.union_comm] at p q
  rw [Set.union_comm _ S,← Set.union_assoc] at r
  have := Capacity.subadd (center U S) X Y
  have := Capacity.subadd U S Y
  have := Capacity.subadd U (S ∪ X) Y
  unfold overlap
  omega

theorem overlap_zero_iff (U : Space E) (S T : Set E) :
    overlap U S T = 0 ↔ rk U (S ∪ T) = rk U S + rk U T := by
  have := Capacity.subadd U S T
  unfold overlap
  omega

theorem nullity_mono (U : Space E) : Monotone (nullity U) := by
  intro S T h
  have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard T S
  rw [Set.inter_eq_right.mpr h] at size
  have gain := Capacity.subadd U S (T \ S)
  rw [Set.union_sdiff_cancel h] at gain
  have := Capacity.card U (T \ S)
  unfold nullity
  omega

end GroupOptimization.GeneralDeltaIP.Grid
