import GeneralDeltaIP.GroupLaws.Bump
import GeneralDeltaIP.Pair.Cells

/-! # Short lifts with a specified nonzero entry -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Relations

open Finset Matrix Module Binary Function Block
open scoped Classical

variable {E M I : Type} {T L : Rel E M} {s r : ℕ}
    {g : M → I} {C : Space I} {f : I → M} {x : Bits (E ⊕ M)} {z : Bits M}
    {y : Bits (E ⊕ M)} {a b : M}

theorem support_pair (ne : a ≠ b) : support (pair a b) = {a,b} := by
  ext i
  rw [mem_pair,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

theorem bits_equal {u v : Bits M} (h : support u = support v) : u = v := by
  funext i
  have e : u i ≠ 0 ↔ v i ≠ 0 := Set.ext_iff.mp h i
  exact (by decide : ∀ s t : ZMod 2, (s ≠ 0 ↔ t ≠ 0) → s = t) _ _ e

theorem OneMore.shift (h : OneMore T L y) (le : L ≤ T) (hx : x ∈ L) :
    OneMore T L (y+x) := by
  have eq : bump L (y+x) = bump L y := by
    ext w
    rw [mem_bump,mem_bump]
    apply or_congr_right
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨_,L.add_mem hx hu,add_assoc ..⟩
    rintro ⟨u,hu,rfl⟩
    exact ⟨_,L.sub_mem hu hx,by abel⟩
  exact ⟨T.add_mem h.1 (le hx),fun hy ↦ h.2.1 ((L.add_mem_iff_left hx).mp hy),eq ▸ h.2.2⟩

theorem light_pair [Fintype M] (even : ∑ i, z i = 0)
    (small : wt z ≤ 2) (nz : z b ≠ 0) : ∃ a, a ≠ b ∧ z = pair a b := by
  have pos : 0 < (support z).ncard := by
    have h := Set.ncard_le_ncard (Set.singleton_subset_iff.mpr (show b ∈ support z from nz))
    rw [Set.ncard_singleton] at h
    exact h
  have two : (support z).ncard = 2 := by
    unfold wt at small
    by_contra bad
    have h : (support z).ncard = 1 := by omega
    rw [Pair.sum_eq_support_card,Nat.card_coe_set_eq,h,Nat.cast_one] at even
    exact one_ne_zero even
  obtain ⟨i,j,ne,eq⟩ := Set.ncard_eq_two.mp two
  have hit : b = i ∨ b = j := by
    simpa only [eq,Set.mem_insert_iff,Set.mem_singleton_iff] using (show b ∈ support z from nz)
  rcases hit with rfl|rfl
  · exact ⟨j,ne.symm,bits_equal (by rw [eq,support_pair ne.symm,Set.pair_comm])⟩
  exact ⟨i,ne,bits_equal (eq.trans (support_pair ne).symm)⟩

end GroupOptimization.GeneralDeltaIP.Relations
