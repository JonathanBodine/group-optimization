import GeneralDeltaChallenges.TrackPaint

/-! # Replacing a contracted vertex by a painted strip -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Switch

variable {E F V W J : Type} {a z : E → V} {l r : F → W} {o : W} {q : V → W}
    {S : Set V} {c : V → Option (PairIndex J)}

private theorem simple_strip (J : Type) (o : W) (h : Distinct l r) :
    Distinct (foot J l o) (tip J r) := by
  constructor
  · rintro (i | i | j) <;> simp [foot,tip,h.1]
  rintro (i | i | i) (j | j | j) <;> simp [foot,tip]
  exact h.2 i j

/-- A color inside the contracted set has precisely its painted zone as fiber. -/
private theorem zone_eq (sh : Shrink q S o) (i : Option (PairIndex J)) :
    color S q c ⁻¹' {i.elim (.inl o) Sum.inr} = zone S c i := by
  ext v
  by_cases hv : v ∈ S
  · have eq := (sh.2.1 v).mpr hv
    cases i <;> cases hc : c v <;> simp [color,zone,hv,eq,hc]
  have ne := mt (sh.2.1 v).mp hv
  cases i <;> simp [zone,color,hv,ne]

private theorem fibers (sh : Shrink q S o) (pt : Paint a z S c) (w : W ⊕ PairIndex J) :
    (color S q c ⁻¹' {w}).Nonempty ∧ Tied a z (color S q c ⁻¹' {w}) := by
  have inside (i : Option (PairIndex J)) :
      (color S q c ⁻¹' {i.elim (.inl o) Sum.inr}).Nonempty ∧
        Tied a z (color S q c ⁻¹' {i.elim (.inl o) Sum.inr}) := by
    rw [zone_eq sh]
    exact ⟨pt.used i,pt.tied i⟩
  rcases w with w | i
  · by_cases eq : w = o
    · subst w
      exact inside none
    obtain ⟨u,hu⟩ := sh.1 w
    have off : u ∉ S := fun h ↦ eq (hu.symm.trans ((sh.2.1 u).mpr h))
    have unique (v : V) (hv : color S q c v = .inl w) : v = u := by
      refine sh.2.2 u off v ?_
      rw [hu]
      by_cases h : v ∈ S
      · cases hc : c v <;> simp [color,h,hc,(sh.2.1 v).mpr h,Ne.symm eq] at hv
      exact Sum.inl.inj ((ite_eq_right h).symm.trans hv)
    refine ⟨⟨u,?_⟩,fun y _ v hv t ht ↦ congrArg y ((unique v hv).trans (unique t ht).symm)⟩
    simp [color,off,hu]
  exact inside (some i)

/-- An edge between different quotient vertices preserves both endpoint colors,
since a painted endpoint facing the exterior has the ground color. -/
private theorem retained (sh : Shrink q S o) (pt : Paint a z S c) (e : E)
    (ne : q (a e) ≠ q (z e)) :
    color S q c (a e) = .inl (q (a e)) ∧ color S q c (z e) = .inl (q (z e)) := by
  have sep (h : a e ∈ S) (k : z e ∈ S) :=
    ne (((sh.2.1 _).mpr h).trans ((sh.2.1 _).mpr k).symm)
  constructor
  · by_cases h : a e ∈ S
    · simp [color,h,pt.outside e h (sep h)]
    simp [color,h]
  by_cases k : z e ∈ S
  · simp [color,k,pt.back e k (fun h ↦ sep h k)]
  simp [color,k]

theorem stripGraph : StripGraph := by
  intro E F V W J a z l r o S q c sh graph pt
  refine ⟨fun w ↦ (fibers sh pt w).1,fun w ↦ (fibers sh pt w).2,simple_strip J o graph.1,?_⟩
  rintro (i | i | j)
  · obtain ⟨e,⟨h,k⟩|⟨h,k⟩⟩ := graph.2.1 i
    · obtain ⟨ha,hz⟩ := retained sh pt e (by rw [h,k]; exact graph.1.1 i)
      exact ⟨e,.inl ⟨ha.trans (congrArg Sum.inl h),hz.trans (congrArg Sum.inl k)⟩⟩
    obtain ⟨ha,hz⟩ := retained sh pt e (by rw [h,k]; exact (graph.1.1 i).symm)
    exact ⟨e,.inr ⟨ha.trans (congrArg Sum.inl h),hz.trans (congrArg Sum.inl k)⟩⟩
  · have h := pt.attach i
    rw [← zone_eq sh,← zone_eq sh] at h
    exact h
  have h := pt.pairs j
  rw [← zone_eq sh,← zone_eq sh] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Tracks
