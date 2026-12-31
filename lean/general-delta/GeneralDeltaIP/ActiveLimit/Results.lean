import GeneralDeltaChallenges.ActiveLimit

/-!
# An active packing bound linear in the residue group size

For a family of one sign, no nonempty subfamily has zero group sum.
Indeed its sum is a binary kernel word of strictly signed value.
The nonempty prefixes thus have distinct nonzero residues.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

private theorem prefix_bound {m : ℕ} {G : Type} [AddCommGroup G] [Fintype G]
    (g : Fin m → G) (s : Finset (Fin m))
    (nz : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, g i ≠ 0) : s.card < Fintype.card G := by
  classical
  let pref (i : Fin m) := s.filter (· ≤ i)
  let total (i) := ∑ j ∈ pref i, g j
  have sep (i j) (hj : j ∈ s) (lt : i < j) : total i ≠ total j := by
    intro same
    have sub : pref i ⊆ pref j := by
      intro k hk
      obtain ⟨h, le⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨h, le.trans lt.le⟩
    have ne : (pref j \ pref i).Nonempty :=
      ⟨j, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hj, le_rfl⟩, fun h ↦ lt.not_ge (mem_filter.mp h).2⟩⟩
    apply nz _ (sdiff_subset.trans (filter_subset ..)) ne
    unfold total at same
    rw [sum_sdiff_eq_sub sub, same, sub_self]
  have inj : Set.InjOn total s := by
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt fun h ↦ sep j i hi h he.symm)
      (le_of_not_gt fun h ↦ sep i j hj h he)
  have sub : s.image total ⊂ univ := by
    refine ⟨subset_univ _, fun h ↦ ?_⟩
    obtain ⟨i, hi, eq⟩ := mem_image.mp (h (mem_univ 0))
    exact nz (pref i) (filter_subset ..) ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩⟩ eq
  simpa only [card_image_iff.mpr inj, card_univ] using card_lt_card sub

theorem activeLimit : ActiveLimit := by
  intro N h r M T W c hM null m f words load
  have : NeZero M := ⟨hM.ne'⟩
  let g (i : Fin m) (a : Fin r) := ((W *ᵥ f i) a : ZMod M)
  have zero (s : Finset (Fin m)) (hs : ∑ i ∈ s, g i = 0) : ∑ i ∈ s, c ⬝ᵥ f i = 0 := by
    rw [← dotProduct_sum]
    apply null
    · intro a
      have nn (i) : 0 ≤ f i a :=
        ((words i).1.2.1 a).elim Eq.ge (fun e ↦ zero_le_one.trans e.ge)
      have lo : 0 ≤ ∑ i ∈ s, f i a := sum_nonneg fun i _ ↦ nn i
      have hi := (sum_le_sum_of_subset_of_nonneg (s := s) (f := fun i ↦ f i a)
        (subset_univ s) (fun i _ _ ↦ nn i)).trans (load a)
      rw [Finset.sum_apply]
      omega
    · rw [mulVec_sum]
      exact sum_eq_zero fun i _ ↦ (words i).1.2.2.1
    · intro a
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp
      rw [mulVec_sum, Finset.sum_apply, Int.cast_sum]
      simpa only [Finset.sum_apply, Pi.zero_apply, g] using congrFun hs a
  let p (i) := 0 < c ⬝ᵥ f i
  have plus := prefix_bound g (univ.filter p) (by
    intro s sub ne eq
    exact (sum_pos (fun i hi ↦ (mem_filter.mp (sub hi)).2) ne).ne' (zero s eq))
  have minus := prefix_bound g (univ.filter (fun i ↦ ¬ p i)) (by
    intro s sub ne eq
    have neg (i) (hi : i ∈ s) : c ⬝ᵥ f i < 0 :=
      lt_of_le_of_ne (le_of_not_gt (mem_filter.mp (sub hi)).2) (words i).2
    exact (sum_neg neg ne).ne (zero s eq))
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card] at plus minus
  have size := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ, Fintype.card_fin] at size
  omega

end GroupOptimization.GeneralDeltaIP.Gain
