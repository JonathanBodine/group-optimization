import GeneralDeltaChallenges.PreferenceLeast

/-! # Finite predecessor sets and witnesses to failure of choice -/

namespace GroupOptimization.GeneralDeltaIP.Preference

theorem minimal : Preference.Minimal := by
  intro I S r fin ne irr trans
  let pred := fun i ↦ {j ∈ S | r j i}
  obtain ⟨i, hi, low⟩ := Set.exists_min_image S (fun i ↦ (pred i).ncard) fin ne
  refine ⟨i, hi, ?_⟩
  intro j hj ji
  have sub : pred j ⊂ pred i := by
    refine ⟨fun k hk ↦ ⟨hk.1, trans k hk.1 j hj i hi hk.2 ji⟩, ?_⟩
    exact fun rev ↦ irr j hj (rev (show j ∈ pred i from ⟨hj, ji⟩)).2
  exact (Set.ncard_lt_ncard sub (fin.subset fun _ e ↦ e.1)).not_ge (low j hj)

theorem failure : Failure := by
  intro h k F d i j bad
  let S := {u | candidate F d i j u}
  have fin : S.Finite := by
    apply ((Set.finite_Ioo (0 : ℤ) F.n).insert j).subset
    intro u hu
    rcases hu with eq | h
    · exact .inl eq
    · exact .inr ⟨h.1, h.2.1⟩
  by_contra none
  have irr : ∀ u ∈ S, ¬earlier F d i u u := by
    intro u hu e
    exact none ⟨u, u, u, hu, hu, hu, e, e, .inl rfl⟩
  have ex : ∃ u, least F d i j u := by
    apply minimal S (earlier F d i) fin ⟨j, .inl rfl⟩ irr
    intro a ha b hb c hc ab bc
    by_contra ac
    exact none ⟨a, b, c, ha, hb, hc, ab, bc, .inr ac⟩
  apply bad
  rw [choice, dite_eq_left ex]
  exact ex.choose_spec

end GroupOptimization.GeneralDeltaIP.Preference
