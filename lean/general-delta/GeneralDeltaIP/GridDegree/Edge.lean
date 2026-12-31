import GeneralDeltaChallenges.GridLevels

/-! # Bounding the size of an edge

On the rows above an edge, the last terminals distinguish different
types, and the edge's own columns distinguish different levels.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

namespace Incidence

theorem range_bound {I E : Type} [Fintype I] (f : I → E) :
    (Set.range f).ncard ≤ Nat.card I := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective

variable {E T : Type} {U : Space E} {Y : Set E} {F : Set (Set T)} {l : ℕ}
    {r : T × Fin l → E} {c : Set T → Fin l → E} {w : E → Bits E}

theorem read_iff (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) {a : T} (ha : a ∈ D)
    (i j : Fin l) : w (r (a,i)) (c D j) = 1 ↔ i ≤ j := by
  rw [tab.bit a (Set.subset_sUnion_of_mem d ha) i D d j]
  simp [ha]

theorem rows (tab : Levels U Y F r c w) {D : Set T} (d : D ∈ F) :
    Distinct (fun i x ↦ w x i) (Y ∪ Set.range (c D))
      (r '' (D ×ˢ (Set.univ : Set (Fin l)))) := by
  constructor
  · rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩
    exact ⟨c D i,.inr (Set.mem_range_self i),((read_iff tab d ha i i).mpr le_rfl).trans_ne
      one_ne_zero⟩
  rintro _ ⟨⟨a,i⟩,⟨ha,_⟩,rfl⟩ _ ⟨⟨b,j⟩,⟨hb,_⟩,rfl⟩ eq
  have same := tab.tag a (Set.subset_sUnion_of_mem d ha) b (Set.subset_sUnion_of_mem d hb)
    i j (fun e he ↦ eq e (.inl he))
  have time : i = j := le_antisymm
    ((read_iff tab d ha i j).mp ((eq _ (.inr (Set.mem_range_self j))).trans
      ((read_iff tab d hb j j).mpr le_rfl)))
    ((read_iff tab d hb j i).mp ((eq _ (.inr (Set.mem_range_self i))).symm.trans
      ((read_iff tab d ha i i).mpr le_rfl)))
  rw [same,time]

end Incidence

theorem edgeSize_of_rows (rows : RowDensity) : EdgeSize := by
  intro n a sparse E T _ _ l U Y F r c w exc tab small pos D d
  have sub : D ×ˢ (Set.univ : Set (Fin l)) ⊆ levelSet F l :=
    fun _ h ↦ ⟨Set.subset_sUnion_of_mem d h.1,h.2⟩
  have off : Disjoint (r '' levelSet F l) (Y ∪ Set.range (c D)) := by
    refine Set.disjoint_union_right.mpr ⟨tab.off,Set.disjoint_left.mpr ?_⟩
    rintro _ mem ⟨j,rfl⟩
    exact tab.ext D d j mem
  have bound := rows n a sparse U _ _ _ w exc tab.basis tab.axes (Set.image_mono sub) off
    (Incidence.rows tab d)
  rw [(tab.inj.mono sub).ncard_image,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] at bound
  have sz := Incidence.range_bound (c D)
  rw [Nat.card_fin] at sz
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ ≤ _ := bound
    _ ≤ a * (l+l) := Nat.mul_le_mul_left _ ((Set.ncard_union_le _ _).trans (Nat.add_le_add small sz))
    _ = 2*a*l := by ring

end GroupOptimization.GeneralDeltaIP.Grid
