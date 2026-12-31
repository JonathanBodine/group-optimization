import GeneralDeltaIP.GridExtract.Basic

/-! # Distant skew circuits or consecutive blocks behind a single pin -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

namespace Extract

variable {E : Type} [Fintype E] {U : Space E} {m d : ℕ} {C : ℕ → Set E} {e : E}

theorem split (h : Ordered U C e d) (i : ℕ) (hi : i ≤ d) :
    overlap U (band C 0 i) (band C i d) ≤ 1 :=
  (overlap_mono U Set.Subset.rfl (Set.subset_insert _ _)).trans (h.split _ hi)

/-- With no interaction at distance m, take every m-th circuit. -/
theorem spaced (h : Ordered U C e d) (pos : 1 ≤ m) (size : d = 1 + (m-1)*m)
    (far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U ∅ P := by
  let D := fun i : Fin m ↦ C (i.val*m)
  have top (i : Fin m) : i.val*m < d := by
    have := Nat.mul_le_mul_right m (show i.val ≤ m-1 by omega)
    omega
  refine collect ∅ D (fun i ↦ h.circuit _ (top i)) ?_ (fun _ ↦ disjoint_bot_left) ?_ ?_
  · intro i j ne
    apply h.apart _ (top i) _ (top j)
    exact fun eq ↦ ne (Fin.ext (Nat.eq_of_mul_eq_mul_right pos eq))
  · intro i
    have tail : later D i ⊆ band C (i.val*m+m) d := by
      rintro x ⟨j,gt,hx⟩
      have step := Nat.mul_le_mul_right m (show i.val+1 ≤ j.val from gt)
      rw [Nat.succ_mul] at step
      exact ⟨_,step,top j,hx⟩
    have zero : overlap U (D i) (later D i) = 0 :=
      Nat.eq_zero_of_le_zero ((overlap_mono U Set.Subset.rfl tail).trans_eq (far _ (top i)))
    have pin := overlap_pin U (D i) (later D i) ∅
    rw [Set.empty_union,zero] at pin
    omega
  rw [overlap_comm]
  exact (overlap_right _ _ _).trans ((rank_empty U).le.trans (Nat.zero_le _))

/-- If C i sees the distant tail, it uses up the one dimension of every
intervening cut. Pinning C i leaves the next m circuits mutually skew. -/
theorem consecutive (h : Ordered U C e d) {i : ℕ} (hi : i < d)
    (hit : overlap U (C i) (band C (i+m) d) ≠ 0) :
    ∃ P : Set (Set E), P.ncard = m ∧ Blocks U (C i) P := by
  have top : i+m < d := by
    by_contra! le
    rw [band_nil C le] at hit
    exact hit (Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty U)))
  let idx := fun j : Fin m ↦ i+1+j.val
  let D := fun j ↦ C (idx j)
  have bounds (j : Fin m) : i < idx j ∧ idx j ≤ i+m := by unfold idx; omega
  have inside (j) : idx j < d := (bounds j).2.trans_lt top
  refine collect (C i) D (fun j ↦ h.circuit _ (inside j)) ?_ ?_ ?_ ?_
  · intro j k ne
    apply h.apart _ (inside j) _ (inside k)
    unfold idx
    omega
  · exact fun j ↦ h.apart _ hi _ (inside j) (bounds j).1.ne
  · intro j
    by_cases last : i+m ≤ idx j
    · have nil : later D j = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨k,gt,_⟩
        have := (bounds k).2
        unfold idx at last this
        omega
      rw [nil]
      exact Nat.eq_zero_of_le_zero ((overlap_right _ _ _).trans_eq (rank_empty _))
    let b := idx j + 1
    have between : b ≤ i+m := by unfold b; omega
    have lo := (bounds j).1
    have left : C i ∪ D j ⊆ band C 0 b :=
      Set.union_subset (in_band (Nat.zero_le _) (lo.trans (Nat.lt_succ_self _)))
        (in_band (Nat.zero_le _) (Nat.lt_succ_self _))
    have right : later D j ⊆ band C b d := by
      rintro x ⟨k,gt,hx⟩
      exact ⟨idx k,by unfold b idx; omega,inside k,hx⟩
    have upper := (overlap_mono U left Set.Subset.rfl).trans
      (split h b (between.trans top.le))
    have lower := overlap_mono U (show C i ⊆ C i from Set.Subset.rfl)
      (band_subset (C := C) (b := d) between le_rfl)
    have pin := overlap_pin U (D j) (band C b d) (C i)
    exact Nat.eq_zero_of_le_zero
      ((overlap_mono (center U (C i)) Set.Subset.rfl right).trans (by omega))
  · have right : ⋃₀ Set.range D ⊆ band C (i+1) d := by
      rintro x ⟨_,⟨j,rfl⟩,hx⟩
      exact ⟨_,(bounds j).1,inside j,hx⟩
    exact (overlap_mono U (in_band (Nat.zero_le _) (Nat.lt_succ_self i)) right).trans
      (split h (i+1) hi)

end Extract

theorem extractBlocks : ExtractBlocks := by
  intro E _ U C e m pos h
  let d := 1 + (m-1)*m
  by_cases far : ∀ i < d, overlap U (C i) (band C (i+m) d) = 0
  · exact ⟨∅,Extract.spaced h pos rfl far⟩
  push Not at far
  obtain ⟨i,hi,hit⟩ := far
  exact ⟨C i,Extract.consecutive h hi hit⟩

end GroupOptimization.GeneralDeltaIP.Grid
