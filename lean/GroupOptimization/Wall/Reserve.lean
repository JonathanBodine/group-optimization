module

public import GroupOptimization.Wall.Marking

/-!
# One common return band

Number the candidate intervals by a quotient of the row index.
Each interval has five extra rows on either side. One interval is
disjoint from every marked row in every family.
-/

@[expose] public section

namespace GroupOptimization.Wall

open GainGraphs WallAccess Sizes Finset
open scoped Classical

variable {w b m n h : ℕ}

theorem reserve (A : Finset (Atom w)) (ha : A.card ≤ J m)
    (hw : (J m + 1) * (n + 10) ≤ w) :
    ∃ b, 5 ≤ b ∧ b+n+5 ≤ w ∧
      ∀ a ∈ A, a.1.1.val + 5 < b ∨ b+n+4 < a.1.1.val := by
  let f (a : Atom w) := a.1.1.val / (n+10)
  have absent : ¬ range (J m+1) ⊆ A.image f := by
    intro hs
    have h := (card_le_card hs).trans (card_image_le.trans ha)
    rw [card_range] at h
    omega
  obtain ⟨i,hi,hn⟩ := not_subset.mp absent
  have stop := (Nat.mul_le_mul_right (n+10) (mem_range.mp hi)).trans hw
  rw [Nat.succ_mul] at stop
  refine ⟨i*(n+10)+5,by omega,by omega,?_⟩
  intro a h
  by_contra! bad
  have hl : i ≤ f a := (Nat.le_div_iff_mul_le (by omega : 0 < n+10)).mpr (by omega)
  have hu : f a < i+1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < n+10)).mpr (by
    rw [Nat.succ_mul]
    omega)
  exact hn (mem_image.mpr ⟨a,h,by omega⟩)

variable {V E G : Type*} {D : GainMultidigraph V E G}
  [AddCommGroup G] [Fintype E] [Fintype V] [Fintype G]
  {K : AddSubgroup G} {W : InteriorWall D w}

omit [Fintype V] [Fintype G] in
theorem Ready.room (r : Ready W m h K) (hm : 2 ≤ m) : 2*m+5 ≤ w :=
  r.width ▸ (extra hm).trans ((margin hm).le.trans (Nat.le_mul_of_pos_right _ r.pos))

theorem Ready.reserve (r : Ready W m h K) (hm : 2 ≤ m) (hj : Fintype.card G ≤ m)
    (F : ∀ χ : Test K, Family W m χ) :
    let n := returnHeight K h
    ∃ b, 5 ≤ b ∧ b+n+5 ≤ w ∧ Returns W K b n ∧
      ∀ χ, CleanBand (F χ).selected b n := by
  have room := candidate_space K hm hj r.pos
  rw [← r.width] at room
  obtain ⟨b,hb,ht,hclean⟩ := Wall.reserve _ (family_bound hj F) room
  refine ⟨b,hb,ht,?_,?_⟩
  · have hq : Fintype.card (G ⧸ K) ≤ m :=
      (Fintype.card_le_of_surjective _ (QuotientAddGroup.mk'_surjective K)).trans hj
    have hr := r.room hm
    apply returns_on W r.proper r.scale (by omega) (by omega)
    · exact fun e he ↦ r.gains e (band_subset_wall W _ _ he)
    · exact fun c _ h' ↦ r.bands c (by omega)
  intro χ
  refine ⟨by omega,returnHeight_pos r.proper h,by omega,?_⟩
  intro a ha
  have := hclean a (mem_biUnion.mpr ⟨χ,mem_univ _,ha⟩)
  omega

end GroupOptimization.Wall
