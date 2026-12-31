import GeneralDeltaChallenges.ForestPattern

/-! # A restricted pair of rooted paths is determined up to a single swap -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

variable {V : Type} {T : Tree V} {D : Set V} {x y u v t s : V}

private theorem matching (eq : ∀ t ∈ D, mark (T.P x) t + mark (T.P y) t =
    mark (T.P u) t + mark (T.P v) t) (same : T.P x ∩ D = T.P u ∩ D) :
    T.P y ∩ D = T.P v ∩ D := by
  ext i
  by_cases hi : i ∈ D
  · have first : i ∈ T.P x ↔ i ∈ T.P u := by
      simpa [hi] using Set.ext_iff.mp same i
    have h := eq i hi
    simp only [mark,first,add_right_inj] at h
    by_cases hy : i ∈ T.P y <;> by_cases hv : i ∈ T.P v <;> simp [hy,hv] at h ⊢
  simp [hi]

private theorem witness (eq : ∀ t ∈ D, mark (T.P x) t + mark (T.P y) t =
    mark (T.P u) t + mark (T.P v) t) (ne : T.P x ∩ D ≠ T.P u ∩ D) :
    ∃ t, (t ∈ T.P x ∧ t ∈ T.P v ∧ t ∉ T.P y ∧ t ∉ T.P u) ∨
         (t ∈ T.P y ∧ t ∈ T.P u ∧ t ∉ T.P x ∧ t ∉ T.P v) := by
  by_contra miss
  apply ne
  ext t
  by_cases ht : t ∈ D
  · have h := eq t ht
    have off := not_exists.mp miss t
    simp only [Set.mem_inter_iff,ht,and_true]
    unfold mark at h
    split_ifs at h <;> norm_num at h <;> tauto
  simp [ht]

private theorem comparable (xt : t ∈ T.P x) (xs : s ∈ T.P x)
    (yt : t ∈ T.P y) (ys : s ∉ T.P y) (us : s ∈ T.P u) (ut : t ∉ T.P u) : False := by
  rcases le_total (T.ht t) (T.ht s) with h|h
  · exact ut (T.nested us (T.chain xt xs h))
  exact ys (T.nested yt (T.chain xs xt h))

theorem swap : Swap := by
  intro V T D x y u v eq
  by_cases same : T.P x ∩ D = T.P u ∩ D
  · exact Or.inl ⟨same,matching eq same⟩
  have rev (t) (h : t ∈ D) : mark (T.P x) t + mark (T.P y) t =
      mark (T.P v) t + mark (T.P u) t := (eq t h).trans (add_comm _ _)
  suffices other : T.P x ∩ D = T.P v ∩ D from Or.inr ⟨other,matching rev other⟩
  by_contra ne
  obtain ⟨t,⟨xt,vt,yt,ut⟩|⟨yt,ut,xt,vt⟩⟩ := witness eq same
  · obtain ⟨s,⟨xs,us,_,vs⟩|⟨ys,vs,xs,_⟩⟩ := witness rev ne
    · exact comparable xt xs vt vs us ut
    exact comparable vt vs xt xs ys yt
  obtain ⟨s,⟨xs,us,ys,_⟩|⟨ys,vs,_,us⟩⟩ := witness rev ne
  · exact comparable ut us yt ys xs xt
  exact comparable yt ys ut us vs vt

end GroupOptimization.GeneralDeltaIP.ForestLift
