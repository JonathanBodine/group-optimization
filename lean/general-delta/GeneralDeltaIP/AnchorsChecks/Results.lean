import GeneralDeltaChallenges.AnchorsChecks

/-! # Distinguishing lifted words and preserving their control values -/

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Relations Border

theorem tests : Tests := by
  intro I C _ H c
  have pick (v : Bits C) : ∃ i, H.symm (v ∘ c) i = 0 → v ∘ c = 0 := by
    by_cases h : v ∘ c = 0
    · exact ⟨Classical.arbitrary I, fun _ ↦ h⟩
    have ne : H.symm (v ∘ c) ≠ 0 := fun eq ↦ h (H.symm.injective (eq.trans (map_zero _).symm))
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext ne)
    exact ⟨i,fun zero ↦ (hi zero).elim⟩
  choose p hp using pick
  exact ⟨p,fun v zero ↦ hp v (zero v)⟩

theorem selectOf (few : Sparse) : Select := by
  classical
  intro I C S _ _ _ _ H c Y
  obtain ⟨p,dist⟩ := tests H c
  have add (x y : Bits I) : control H p Y (x+y) = control H p Y x + control H p Y y := by
    apply Prod.ext
    · funext i
      simp [control]
    · funext s
      simp [control, evaluate, add_mul, Finset.sum_add_distrib]
  obtain ⟨D,small,keep⟩ := few c (control H p Y) add
  exact ⟨p,D,small,dist,keep⟩

theorem respond : Respond := by
  intro I C S _ H c p Y D keep v
  have check := keep v
  unfold control at check
  obtain ⟨pins,totals⟩ := Prod.mk.inj check
  refine ⟨H.symm (masked D (v ∘ c)) - H.symm (v ∘ c), ?_, ?_, ?_⟩
  · rw [map_sub, H.apply_symm_apply, H.apply_symm_apply, sub_add_cancel]
  · intro u
    exact sub_eq_zero.mpr (congrFun pins u)
  · funext s
    simp only [evaluate, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun totals s)

theorem determine : Determine := by
  rintro I C S _ H c p Y D dist keep x zero ⟨v,hx⟩
  have check := keep v
  unfold control at check
  rw [← hx, H.symm_apply_apply] at check
  have van : v ∘ c = 0 := by
    apply dist v
    intro u
    exact (congrFun (Prod.mk.inj check).1 u).symm.trans (zero u)
  apply H.injective
  rw [hx, van, map_zero]
  funext i
  simp [masked]

end GroupOptimization.GeneralDeltaIP.Anchors
