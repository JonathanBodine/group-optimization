import GeneralDeltaChallenges.WallGraphLink

/-! # Vertex connectivity of a graphical list after one deletion -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations WallRegion Clique
open scoped Classical

theorem robust : Robust := by
  intro M V a b X together D small w step u hu out v hv away
  let A := {z | z ∉ D ∧ w z = w u}
  let S := {e | a e ∈ A ∨ b e ∈ A}
  have first : ∃ e ∈ X, e ∈ S := by
    rcases hu with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
    · exact ⟨e,he,.inl ⟨out,rfl⟩⟩
    exact ⟨e,he,.inr ⟨out,rfl⟩⟩
  have both (e : M) (he : e ∈ X) (hit : e ∈ S) :
      (a e ∉ D → a e ∈ A) ∧ (b e ∉ D → b e ∈ A) := by
    rcases hit with h|h
    · exact ⟨fun _ ↦ h,fun n ↦ ⟨n,(step e he h.1 n).symm.trans h.2⟩⟩
    exact ⟨fun n ↦ ⟨n,(step e he n h.1).trans h.2⟩,fun _ ↦ h⟩
  have mask : Mask (graph a b) X S := by
    rintro _ ⟨p,rfl⟩
    -- Normalize at the unique deleted vertex incident to the list, if present.
    obtain ⟨c,base⟩ : ∃ c : ZMod 2, ∀ z ∈ vertices a b X, z ∈ D → p z = c := by
      rcases (vertices a b X ∩ D).eq_empty_or_nonempty with empty|⟨z,hz⟩
      · exact ⟨0,fun y hy d ↦ (Set.notMem_empty y (empty ▸ ⟨hy,d⟩)).elim⟩
      exact ⟨p z,fun y hy d ↦ congrArg p (small ⟨hy,d⟩ hz)⟩
    let q := A.indicator (fun z ↦ p z + c)
    have norm (z) (hz : z ∈ vertices a b X) (keep : z ∉ D → z ∈ A) : q z = p z + c := by
      by_cases d : z ∈ D
      · have miss : z ∉ A := fun h ↦ h.1 d
        rw [base z hz d,CharTwo.add_self_eq_zero]
        exact Set.indicator_of_notMem miss _
      exact Set.indicator_of_mem (keep d) _
    refine ⟨_,⟨q,rfl⟩,?_⟩
    intro e he
    by_cases hit : e ∈ S
    · rw [Set.indicator_of_mem hit]
      change q (a e) + q (b e) = p (a e) + p (b e)
      rw [norm _ (.inl ⟨e,he,rfl⟩) (both e he hit).1,
        norm _ (.inr ⟨e,he,rfl⟩) (both e he hit).2,
        add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    rw [Set.indicator_of_notMem hit]
    change q (a e) + q (b e) = 0
    have left : a e ∉ A := fun h ↦ hit (.inl h)
    have right : b e ∉ A := fun h ↦ hit (.inr h)
    simp [q,left,right]
  have all : X ⊆ S := (together.2 S mask).resolve_right (by
    obtain ⟨e,he,hit⟩ := first
    exact fun sub ↦ sub he hit)
  rcases hv with ⟨e,he,rfl⟩|⟨e,he,rfl⟩
  · exact ((both e he (all he)).1 away).2.symm
  exact ((both e he (all he)).2 away).2.symm

end GroupOptimization.GeneralDeltaIP.WallGraph
