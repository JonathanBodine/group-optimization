import GeneralDeltaIP.GridFewTypes.Nullity

/-! # Connectivity when the repeated pattern uses few row types -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Binary Relations Mark Block
open scoped Classical

namespace Few

variable {E : Type} [Fintype E] {U V : Space E} {X Y S : Set E} {Q : Set (Set E)}

/-- The bundle already supplies all but at most one of the dependencies
seen after pinning the first terminal. -/
theorem overlap_bound (bundle : Bundle U Q) (sub : V ≤ U)
    (low : nullity (center V X) (⋃₀ Q) ≤ Q.ncard) : overlap V (⋃₀ Q) X ≤ 1 := by
  have up : rk V (⋃₀ Q) ≤ rk U (⋃₀ Q) :=
    Submodule.finrank_mono (project_mono sub _)
  have lower := bundle.size
  have pin := Outside.pin_rank V X (⋃₀ Q)
  have := Capacity.card U (⋃₀ Q)
  unfold nullity at low lower
  unfold overlap
  omega

theorem connects {t m : ℕ} (full : rk V Y = t)
    (small : rk (center V X) Y ≤ m) (loss : overlap V S X ≤ 1) :
    Connects (center V S) X Y (t - m - 1) := by
  have left : t - m ≤ overlap V Y X := by
    have pin := Outside.pin_rank V X Y
    unfold overlap
    omega
  have lower := left.trans (Capacity.mono_left V X (show Y ⊆ S ∪ Y from Set.subset_union_right))
  rw [← overlap_pin,overlap_comm (center V S)] at lower
  have bound : t - m - 1 ≤ overlap (center V S) X Y := by omega
  exact fun A sub dis ↦ bound.trans (Capacity.connects_overlap _ _ _ A sub dis)

end Few

theorem fewTypes : FewTypes := by
  intro E _ U X Y P Q t f w z H W Z σ F h
  let R := ordinary X Y P
  let K := W ∩ z ⁻¹' (⋃₀ F)
  let D := R \ K
  let V := center U D
  have sub : K ⊆ R := Set.inter_subset_left.trans h.win.rows
  have xr : Disjoint X R := Set.disjoint_left.mpr fun _ x r ↦ r (.inl (.inl x))
  have yr : Disjoint Y R := Set.disjoint_left.mpr fun _ y r ↦ r (.inl (.inr y))
  obtain ⟨basis,axes⟩ := Few.remaining R sub xr h.table.first h.table.axes
  have full : rk V Y = t := by
    have ind := Capacity.sub_ind h.table.last.1
      (show Y ∪ D ⊆ Y ∪ R from Set.union_subset_union_right _ Set.sdiff_subset)
    have off := yr.mono_right (show D ⊆ R from Set.sdiff_subset)
    exact (Few.retained_rank ind off).trans h.table.right
  have small : rk (center V X) Y ≤ (⋃₀ F).ncard := by
    have cost : rk (center V X) Y ≤ (z '' K).ncard :=
      Few.rank_types basis axes fun r hr s hs ↦ (h.table.tag r (sub hr) s (sub hs)).mp
    apply cost.trans
    refine Set.ncard_le_ncard ?_
    rintro _ ⟨r,hr,rfl⟩
    exact hr.2
  have loss : overlap V (⋃₀ Q) X ≤ 1 :=
    Few.overlap_bound (h.table.bundle.subset h.win.sub) (show V ≤ U from inf_le_left)
      (Few.nullity_bound h (center V X) axes)
  have link := Few.connects full small loss
  unfold V at link
  rw [← center_union,Set.union_comm,center_union] at link
  exact link.unpin

end GroupOptimization.GeneralDeltaIP.Grid
