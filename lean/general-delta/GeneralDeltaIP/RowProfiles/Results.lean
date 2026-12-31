import GeneralDeltaChallenges.RowProfiles

/-! # Unions of rows and the lattice of upward closed sets -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset

variable {V : Type} [DecidableEq V] {L R T : Finset (Finset V)} {F : Finset V → ℚ}
  {A B S : Finset V} {x y z v : V}

theorem mem_rows :
    S ∈ rows L F ↔ S ∈ L ∧ 0 < F S ∧ ∀ Y ∈ L, Y ⊂ S → F Y ≤ 0 := mem_filter

theorem rows_subset : rows L F ⊆ L := filter_subset _ _

theorem exists_row (hx : S ∈ L) (hf : 0 < F S) : ∃ X ∈ rows L F, X ⊆ S := by
  let C := L.filter fun Y ↦ Y ⊆ S ∧ 0 < F Y
  obtain ⟨X, hX, minX⟩ := C.exists_min_image card
    ⟨S, mem_filter.mpr ⟨hx, Subset.rfl, hf⟩⟩
  obtain ⟨hm, hs, hp⟩ := mem_filter.mp hX
  refine ⟨X, mem_rows.mpr ⟨hm, hp, ?_⟩, hs⟩
  intro Y hy hys
  exact le_of_not_gt fun h ↦ (card_lt_card hys).not_ge
    (minX Y (mem_filter.mpr ⟨hy, hys.1.trans hs, h⟩))

@[simp] theorem mem_sky : x ∈ sky R ↔ ∃ S ∈ R, x ∈ S := by simp [sky]

@[simp] theorem mem_outside : x ∈ outside R v ↔ ¬ higher R x v := by
  constructor
  · intro h p
    obtain ⟨S, hs, hx⟩ := mem_sky.mp h
    obtain ⟨hr, hv⟩ := mem_filter.mp hs
    exact hv (p S hr hx)
  intro h
  by_contra hn
  apply h
  intro S hs hx
  by_contra hv
  exact hn (mem_sky.mpr ⟨S, mem_filter.mpr ⟨hs, hv⟩, hx⟩)

omit [DecidableEq V] in
theorem higher.refl (R : Finset (Finset V)) (x : V) : higher R x x := fun _ _ h ↦ h

omit [DecidableEq V] in
theorem higher.trans (h : higher R x y) (k : higher R y z) : higher R x z :=
  fun S hs hx ↦ k S hs (h S hs hx)

theorem Up.union (h : Up R A) (k : Up R B) : Up R (A ∪ B) := by
  refine ⟨union_subset h.1 k.1, fun x hx y p ↦ mem_union.mpr ?_⟩
  exact (mem_union.mp hx).imp (fun ha ↦ h.2 x ha y p) (fun hb ↦ k.2 x hb y p)

theorem Up.inter (h : Up R A) (k : Up R B) : Up R (A ∩ B) := by
  refine ⟨inter_subset_left.trans h.1, fun x hx y p ↦ mem_inter.mpr ?_⟩
  exact ⟨h.2 x (mem_inter.mp hx).1 y p, k.2 x (mem_inter.mp hx).2 y p⟩

theorem up_of_mem (h : S ∈ R) : Up R S :=
  ⟨fun _ hx ↦ mem_sky.mpr ⟨_, h, hx⟩, fun _ hx _ p ↦ p _ h hx⟩

theorem up_union (h : T ⊆ R) : Up R (sky T) := by
  constructor
  · intro x hx
    obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
    exact (up_of_mem (h hs)).1 hxs
  intro x hx y p
  obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
  exact mem_sky.mpr ⟨S, hs, p S (h hs) hxs⟩

theorem up_sky (R : Finset (Finset V)) : Up R (sky R) := up_union Subset.rfl

theorem up_outside (R : Finset (Finset V)) (v : V) : Up R (outside R v) :=
  up_union (filter_subset _ _)

theorem Reward.sky_mem (h : Reward L F) (ht : T ⊆ L) : sky T ∈ L := by
  induction T using Finset.induction_on with
  | empty => simpa [sky] using h.empty
  | @insert X T _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    simpa only [sky, biUnion_insert, id_eq] using h.union hx (ih ht)

/-- The least lattice member containing a point of an upset stays inside the upset. -/
theorem Reward.up_mem_of_subset (h : Reward L F) (hr : R ⊆ L) (ha : Up R A) : A ∈ L := by
  let C := L.filter (· ⊆ A)
  have eq : sky C = A := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hs, hxs⟩ := mem_sky.mp hx
      exact (mem_filter.mp hs).2 hxs
    intro hx
    obtain ⟨S, hs, hxs⟩ := mem_sky.mp (ha.1 hx)
    let D := L.filter (x ∈ ·)
    obtain ⟨X, hm, least⟩ := D.exists_min_image card ⟨S, mem_filter.mpr ⟨hr hs, hxs⟩⟩
    obtain ⟨hl, hX⟩ := mem_filter.mp hm
    refine mem_sky.mpr ⟨X, mem_filter.mpr ⟨hl, ?_⟩, hX⟩
    intro y hy
    apply ha.2 x hx y
    intro Y hY hxy
    have heq : X ∩ Y = X := eq_of_subset_of_card_le inter_subset_left
      (least _ (mem_filter.mpr ⟨h.inter hl (hr hY), mem_inter.mpr ⟨hX, hxy⟩⟩))
    exact inter_eq_left.mp heq hy
  exact eq ▸ h.sky_mem (show C ⊆ L from filter_subset _ _)

theorem Reward.up_mem (h : Reward L F) (ha : Up (rows L F) A) : A ∈ L :=
  h.up_mem_of_subset rows_subset ha

/-- Every enlarging row has strictly positive marginal reward. -/
theorem Reward.row_gain (h : Reward L F) (ha : A ∈ L) (hs : S ∈ rows L F)
    (hne : ¬ S ⊆ A) : F A < F (S ∪ A) := by
  obtain ⟨hl, hp, hmin⟩ := mem_rows.mp hs
  have hlt : S ∩ A ⊂ S :=
    Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he ↦ hne (inter_eq_left.mp he)⟩
  have hdiff := (hmin _ (h.inter hl ha) hlt).trans_lt hp
  exact lt_of_add_lt_add_left ((add_lt_add_left hdiff (F A)).trans_le (h.sup hl ha))

theorem Reward.row_union (h : Reward L F) (ht : T ⊆ rows L F) :
    Up (rows L F) (sky T) ∧ sky T ∈ L ∧ 0 ≤ F (sky T) := by
  refine ⟨up_union ht, h.up_mem (up_union ht), ?_⟩
  induction T using Finset.induction_on with
  | empty => simp [sky, h.zero]
  | @insert X T _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    rw [show sky (insert X T) = X ∪ sky T from biUnion_insert]
    by_cases hx' : X ⊆ sky T
    · rw [union_eq_right.mpr hx']
      exact ih ht
    exact (ih ht).trans (h.row_gain (h.up_mem (up_union ht)) hx hx').le

theorem Reward.row_union_pos (h : Reward L F) (ht : T ⊆ rows L F) (ne : T.Nonempty) :
    0 < F (sky T) := by
  induction T using Finset.induction_on with
  | empty => simp at ne
  | @insert X T _ ih =>
    obtain ⟨hx, ht⟩ := insert_subset_iff.mp ht
    rw [show sky (insert X T) = X ∪ sky T from biUnion_insert]
    by_cases hx' : X ⊆ sky T
    · rw [union_eq_right.mpr hx']
      refine ih ht (nonempty_iff_ne_empty.mpr ?_)
      intro he
      have hx0 : X = ∅ := by simpa [he, sky] using hx'
      have hp := (mem_rows.mp hx).2.1
      simp [hx0, h.zero] at hp
    exact (h.row_union ht).2.2.trans_lt (h.row_gain (h.up_mem (up_union ht)) hx hx')

theorem Reward.sky (h : Reward L F) :
    Up (rows L F) (sky (rows L F)) ∧ sky (rows L F) ∈ L ∧ 0 ≤ F (sky (rows L F)) :=
  h.row_union Subset.rfl

theorem Reward.outside (h : Reward L F) (v : V) :
    Up (rows L F) (outside (rows L F) v) ∧ outside (rows L F) v ∈ L ∧
      0 ≤ F (outside (rows L F) v) :=
  h.row_union (filter_subset _ _)

theorem rowProfiles : RowProfiles :=
  fun h ↦ ⟨fun _ hx hf ↦ exists_row hx hf, fun _ ht ↦ h.row_union ht, fun _ ha ↦ h.up_mem ha⟩

end GroupOptimization.GeneralDeltaIP.PolyHit
