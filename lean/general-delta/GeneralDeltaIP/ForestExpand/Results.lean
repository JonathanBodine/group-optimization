import GeneralDeltaChallenges.ForestGrowth

/-! # Extending a rooted forest up to all reachable vertices -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

theorem grow : Grow := by
  intro V E _ a z F G disj
  let forests : Set (Set V) := {U | (∀ v ∈ G, v ∈ U) ∧ (∀ v ∈ U, v ∉ F) ∧
    ∃ (up : V → V) (ht : V → ℕ),
      (∀ v, (v ∉ U ∨ v ∈ G) → up v = v) ∧
      ∀ v ∈ U, v ∉ G → up v ∈ U ∧ ht (up v) < ht v ∧ ∃ e, adjacent a z e v (up v)}
  have start : (G : Set V) ∈ forests := by
    refine ⟨fun _ h ↦ h, fun v h hf ↦ Finset.disjoint_left.mp disj hf h,
      id, fun _ ↦ 0, fun _ _ ↦ rfl, ?_⟩
    exact fun _ h out ↦ (out h).elim
  obtain ⟨U,⟨roots,safe,up,ht,fixed,back⟩,best⟩ :=
    Set.exists_max_image forests Set.ncard (Set.toFinite _) ⟨_,start⟩
  refine ⟨⟨U,up,ht,roots,safe,?_,fixed,back⟩⟩
  intro e x y edge hx hy
  by_contra miss
  have ne (v : V) (hv : v ∈ U) : v ≠ y := fun eq ↦ miss (eq ▸ hv)
  have extend : insert y U ∈ forests := by
    refine ⟨fun v h ↦ Set.mem_insert_of_mem y (roots v h), ?_,
      (fun v ↦ if v = y then x else up v),
      (fun v ↦ if v = y then ht x + 1 else ht v), ?_, ?_⟩
    · rintro v (rfl | hv)
      · exact hy
      exact safe v hv
    · intro v h
      have vy : v ≠ y := by
        rintro rfl
        exact h.elim (fun hn ↦ hn (Set.mem_insert _ _)) (fun hg ↦ miss (roots v hg))
      simp only [ite_eq_right vy]
      exact fixed v (h.imp_left fun hn hv ↦ hn (Set.mem_insert_of_mem y hv))
    · rintro v (rfl | hv) out
      · simp only [ite_true, ite_eq_right (ne x hx)]
        refine ⟨Set.mem_insert_of_mem _ hx, Nat.lt_succ_self _, e, ?_⟩
        exact edge.elim (fun h ↦ Or.inr ⟨h.2,h.1⟩) (fun h ↦ Or.inl ⟨h.2,h.1⟩)
      obtain ⟨hu,lt,step⟩ := back v hv out
      simp only [ite_eq_right (ne v hv), ite_eq_right (ne _ hu)]
      exact ⟨Set.mem_insert_of_mem _ hu,lt,step⟩
  have le := best _ extend
  rw [Set.ncard_insert_of_notMem miss] at le
  omega

end GroupOptimization.GeneralDeltaIP.ForestLift
