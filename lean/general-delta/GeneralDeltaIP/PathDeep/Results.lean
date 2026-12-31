import GeneralDeltaChallenges.PathHit

/-! # Two cuts meeting every path that touches a deepest path -/

namespace GroupOptimization.GeneralDeltaIP.PathHit

open Finset Matrix
open scoped Classical

variable {r n m : ℕ} {Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {C : Fin r → Finset (Fin m)} {a c : Fin n → Fin m} {J : Finset (Fin n)}

private theorem dominates (lam : nested C) {u v : Fin m} {p : Fin r}
    (hu : u ∈ C p) (hv : v ∉ C p) {x y : Fin m}
    (depth : (shared C x y).card ≤ (shared C u v).card) :
    ¬ (x ∈ C p ∧ y ∈ C p) := by
  rintro ⟨hx,hy⟩
  have sub : shared C u v ⊆ shared C x y := by
    intro i hi
    obtain ⟨ui, vi⟩ := (mem_filter.mp hi).2
    have le : C p ⊆ C i := by
      rcases lam p i with h | h | h
      · exact h
      · exact (hv (h vi)).elim
      exact (disjoint_left.mp h hu ui).elim
    exact mem_filter.mpr ⟨mem_univ _, le hx, le hy⟩
  have eq := eq_of_subset_of_card_le sub depth
  have hp : p ∈ shared C x y := mem_filter.mpr ⟨mem_univ _,hx,hy⟩
  rw [← eq] at hp
  exact hv (mem_filter.mp hp).2.2

private theorem side (lam : nested C) (draw : draws Y C a c) (u v : Fin m)
    (depth : ∀ k ∈ J, (shared C (a k) (c k)).card ≤ (shared C u v).card) :
    ∃ B : Finset (Fin r), B.card ≤ 1 ∧
      ∀ k ∈ J, ∀ i, u ∈ C i → v ∉ C i → Y i k ≠ 0 → hits Y B k := by
  let L := univ.filter fun i ↦ u ∈ C i ∧ v ∉ C i
  by_cases ne : L.Nonempty
  · obtain ⟨p, hp, max⟩ := exists_max_image L (fun i ↦ (C i).card) ne
    obtain ⟨hu, hv⟩ := (mem_filter.mp hp).2
    refine ⟨{p}, by simp, ?_⟩
    intro k hk i ui vi nz
    have le : C i ⊆ C p := by
      rcases lam i p with h | h | h
      · exact h
      · have hi : i ∈ L := mem_filter.mpr ⟨mem_univ _,ui,vi⟩
        exact (eq_of_subset_of_card_le h (max i hi)).symm.subset
      exact (disjoint_left.mp h ui hu).elim
    have out := dominates lam hu hv (depth k hk)
    refine ⟨p, mem_singleton_self _, (draw p k).mpr ?_⟩
    rcases (draw i k).mp nz with ⟨h,_⟩ | ⟨_,h⟩
    · exact Or.inl ⟨le h, fun e ↦ out ⟨le h,e⟩⟩
    exact Or.inr ⟨fun e ↦ out ⟨e,le h⟩,le h⟩
  exact ⟨∅, by simp, fun _ _ i ui vi _ ↦
    (ne ⟨i,mem_filter.mpr ⟨mem_univ _,ui,vi⟩⟩).elim⟩

theorem deepest : Deepest := by
  intro r n m Y C a c lam draw J ne
  obtain ⟨j, hj, depth⟩ := exists_max_image J (fun k ↦ (shared C (a k) (c k)).card) ne
  obtain ⟨L, left, lhit⟩ := side lam draw (a j) (c j) depth
  have flip : shared C (c j) (a j) = shared C (a j) (c j) := by
    ext i
    simp [shared, and_comm]
  obtain ⟨R, right, rhit⟩ := side (J := J) lam draw (c j) (a j) (by rw [flip]; exact depth)
  refine ⟨j, hj, L ∪ R, (card_union_le _ _).trans (Nat.add_le_add left right), ?_⟩
  rintro k hk ⟨i, first, second⟩
  rcases (draw i j).mp first with ⟨ha,hc⟩ | ⟨ha,hc⟩
  · obtain ⟨p,hp,nz⟩ := lhit k hk i ha hc second
    exact ⟨p,mem_union_left _ hp,nz⟩
  obtain ⟨p,hp,nz⟩ := rhit k hk i hc ha second
  exact ⟨p,mem_union_right _ hp,nz⟩

end GroupOptimization.GeneralDeltaIP.PathHit
