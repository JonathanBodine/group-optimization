import GeneralDeltaChallenges.GridSlots

/-! # Consecutive slots with a common palette

Group the given intervals into as many equal blocks as the desired
length. Either each block uses every available type, or one block has a
strictly smaller palette and the argument repeats inside it.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

namespace Palettes

variable {E : Type} {P : Set (Set E)} {k l : ℕ}

theorem group {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) (pos : 0 < k) :
    Slots P f (fun i ↦ g (i*k)) l := by
  have inc : StrictMono (fun i : ℕ ↦ i*k) := fun _ _ h ↦ Nat.mul_lt_mul_of_pos_right h pos
  refine ⟨s.1.comp inc,?_⟩
  intro i hi
  obtain ⟨C,c,sub⟩ := s.2 _ (inc hi)
  refine ⟨C,c,fun e he ↦ ⟨(sub he).1,?_⟩⟩
  exact (sub he).2.trans_le (s.1.monotone (inc (Nat.lt_succ_self i)))

theorem block {f : E → ℕ} {g : ℕ → ℕ} (s : Slots P f g (l*k)) {i : ℕ} (hi : i < l) :
    Slots P f (fun j ↦ g (i*k+j)) k := by
  refine ⟨fun _ _ h ↦ s.1 (Nat.add_lt_add_left h _),?_⟩
  intro j hj
  have last := Nat.mul_le_mul_right k hi
  rw [Nat.succ_mul] at last
  exact s.2 (i*k+j) ((Nat.add_lt_add_left hj _).trans_le last)

theorem choose (t l c : ℕ) (pos : 0 < l) :
    ∃ k : ℕ, 0 < k ∧ ∀ {E : Type} (P : Set (Set E)) (R : Set E)
      (f : E → ℕ) (z : E → RowType t) (g : ℕ → ℕ),
      Slots P f g k → (palette R f z (g 0) (g k)).ncard ≤ c →
      ∃ g' Z, Slots P f g' l ∧ ∀ i < l, palette R f z (g' i) (g' (i+1)) = Z := by
  induction c with
  | zero =>
    refine ⟨l,pos,?_⟩
    intro E P R f z g s few
    refine ⟨g,∅,s,?_⟩
    intro i hi
    apply Set.eq_empty_of_subset_empty
    rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
    exact (not_lt.mpr few) ((Set.ncard_pos (Set.toFinite _)).mpr
      ⟨z e,e,⟨mem,(s.1.monotone (Nat.zero_le i)).trans lo,
        up.trans_le (s.1.monotone hi)⟩,rfl⟩)
  | succ c ih =>
    obtain ⟨k,hk,prev⟩ := ih
    refine ⟨l*k,Nat.mul_pos pos hk,?_⟩
    intro E P R f z g s few
    let Z := palette R f z (g 0) (g (l*k))
    by_cases all : ∀ i < l, palette R f z (g (i*k)) (g ((i+1)*k)) = Z
    · exact ⟨_,Z,group s hk,all⟩
    obtain ⟨i,hi,miss⟩ := not_forall₂.mp all
    have strict : palette R f z (g (i*k)) (g ((i+1)*k)) ⊂ Z := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨?_,miss⟩
      rintro _ ⟨e,⟨mem,lo,up⟩,rfl⟩
      exact ⟨e,⟨mem,(s.1.monotone (Nat.zero_le _)).trans lo,
        up.trans_le (s.1.monotone (Nat.mul_le_mul_right k hi))⟩,rfl⟩
    apply prev P R f z _ (block s hi)
    rw [Nat.add_zero,← Nat.succ_mul]
    exact Nat.le_of_lt_succ ((Set.ncard_lt_ncard strict).trans_le few)

end Palettes

theorem samePalette : SamePalette := by
  intro t l
  rcases l.eq_zero_or_pos with rfl | pos
  · exact ⟨0,fun _ _ _ _ g s ↦ ⟨g,∅,s,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩⟩
  obtain ⟨k,_,pick⟩ := Palettes.choose t l (2^t) pos
  refine ⟨k,fun P R f z g s ↦ pick P R f z g s ?_⟩
  exact (Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp [RowType])

end GroupOptimization.GeneralDeltaIP.Grid
