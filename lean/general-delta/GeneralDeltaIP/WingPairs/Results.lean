import GeneralDeltaIP.WingPairs.Read

/-! # Pair sums and assignment of wings

In rank at most two, the only readings left to check beyond the
coordinates are sums of two distinct directions. A represented sum
cannot straddle a cut of the simplified labels when each summand is
witnessed on just one side (0cd950cacba72db5).
-/

namespace GroupOptimization.GeneralDeltaIP.Wing

open Binary Block Finset
open scoped Classical

variable {ι : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {D A R : Set ι}

theorem Shows.sums (h : Shows U D A) : Sums U D A := by
  rintro i hi j hj ⟨x,hx,ne⟩
  let q : ι → ((ι → ZMod 2) →ₗ[ZMod 2] ZMod 2) := LinearMap.proj
  let g := q i + q j
  have reads : Reads U D g := by
    intro y _ zero
    change y i + y j = 0
    rw [zero _ hi,zero _ hj,zero_add]
  exact h g reads ⟨x,hx,(by decide : ∀ a b : ZMod 2, a ≠ b → a + b ≠ 0) _ _ ne⟩

theorem pairTest : PairTest := by
  intro ι _ B D A sub bound
  refine ⟨Shows.sums,?_⟩
  rintro sums g reads ⟨x,hx,ne⟩
  obtain ⟨S,size,eq⟩ := reads.sparse
  have le := size.trans bound
  have pos : 0 < S.card := by
    apply card_pos.mpr
    by_contra! empty
    exact ne (by simp [eq x hx,empty])
  rcases (show S.card = 1 ∨ S.card = 2 by omega) with one | two
  · obtain ⟨i,rfl⟩ := card_eq_one.mp one
    exact ⟨i,sub i.property,fun y hy ↦ by simpa using (eq y hy).symm⟩
  obtain ⟨i,j,ij,rfl⟩ := card_eq_two.mp two
  have add (y) (hy : y ∈ B) : g y = y i + y j := by simpa [ij] using eq y hy
  have diff : x i ≠ x j := by
    intro same
    exact ne ((add x hx).trans ((by decide : ∀ a b : ZMod 2, a = b → a + b = 0) _ _ same))
  obtain ⟨k,hk,h⟩ := sums i i.property j j.property ⟨x,hx,diff⟩
  exact ⟨k,hk,fun y hy ↦ (h y hy).trans (add y hy).symm⟩

/-- Every live coordinate is represented on one of the two shores. -/
private theorem opposite_zero (hr : Simplifies U R) {T : Set R} {x y : ι → ZMod 2}
    (hx : x ∈ U) (hy : y ∈ U) (left : ∀ i ∈ T, x i.val = 0)
    (right : ∀ i ∈ Tᶜ, y i.val = 0) (k : ι) (ne : x k ≠ 0) : y k = 0 := by
  obtain ⟨j,hj,eq⟩ := (hr.cover k).resolve_left (fun h ↦ ne (h x hx))
  exact (eq y hy).trans (right ⟨j,hj⟩ (fun mem ↦ ne ((eq x hx).trans (left _ mem))))

theorem majority : Majority := by
  intro ι C _ B P p I R sys hr A c
  by_contra bad
  unfold Determines at bad
  push Not at bad
  obtain ⟨⟨x,hx,left,i,hi,ni⟩,⟨y,hy,right,j,hj,nj⟩⟩ := bad
  have yi := opposite_zero hr hx hy left right i ni
  have xj := opposite_zero hr hy hx right (by simpa using left) j nj
  have ne : i ≠ j := fun eq ↦ ni (eq.symm ▸ xj)
  have two : 2 ≤ Nat.card (fiber p c) := by
    rw [Nat.card_coe_set_eq]
    have sub : ({i,j} : Set ι) ⊆ fiber p c := Set.insert_subset hi (Set.singleton_subset_iff.mpr hj)
    simpa [ne] using Set.ncard_le_ncard sub
  have sums := (sys.wings c two).2.1.sums
  obtain ⟨k,_,eq⟩ := sums i hi j hj ⟨x,hx,fun he ↦ ni (he.trans xj)⟩
  have xk : x k ≠ 0 := by rwa [eq x hx,xj,add_zero]
  have yk := opposite_zero hr hx hy left right k xk
  rw [eq y hy,yi,zero_add] at yk
  exact nj yk

end GroupOptimization.GeneralDeltaIP.Wing
