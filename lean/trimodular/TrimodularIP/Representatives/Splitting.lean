import TrimodularIP.Representatives.CircuitLifts
import TrimodularIP.Representatives.Descent

/-!
# Splitting in a connected TU space

The splitting rule from Lemma 2.1(e) also holds for a congruence in
place of a real linear form. We quotient by the missed circuit, choose
a charged conforming summand of the projected vector, then lift it.
Both terms retain the charge because the entire hidden line is neutral.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {G : AddSubgroup (ι → ℤ)} {q r : ι → ℤ} {i : ι}

theorem conformalOutside (hV : UnitSpace V) (hr : realVec r ∈ V) (hne : r ∉ G) :
    ∃ q, Circuit V q ∧ support q ⊆ support r ∧ q ∉ G := by
  by_contra! hn
  exact hne (fromConformal hV hr (fun q hq hc ↦ hn q hq (by simpa using hc.subset)))

/-- If a circuit meeting q lies outside the subgroup, then its projection
away from q lies outside the projected subgroup. -/
private theorem outsideImage (hV : UnitSpace V) (hq : Circuit V q) (h0 : q ∈ G)
    (hr : realVec r ∈ V) (hne : r ∉ G) :
    hide (support q) r ∉ (G ⊓ lattice V).map (hideInt (support q)) := by
  rintro ⟨v, ⟨hv, hv'⟩, he⟩
  change hide (support q) v = hide (support q) r at he
  have hs : support (r - v) ⊆ support q := hide_eq_zero.mp (by rw [hide_sub, he, sub_self])
  obtain ⟨t, ht⟩ := integerMultiple hV hq
    (show realVec (r - v) ∈ V by rw [real_sub]; exact V.sub_mem hr hv') hs
  apply hne
  rw [sub_eq_iff_eq_add.mp ht]
  exact G.add_mem (G.zsmul_mem h0 t) hv

/-- Lemma 2.1(e), local splitting rule for a general additive subgroup.
A circuit q in the subgroup that meets a circuit outside is a sum of
two circuits outside. -/
theorem splitMeeting (hV : UnitSpace V) (hq : Circuit V q) (hr : Circuit V r)
    (h0 : q ∈ G) (hne : r ∉ G) (hi : q i ≠ 0) (hi' : r i ≠ 0) :
    ∃ u v, Circuit V u ∧ Circuit V v ∧ u ∉ G ∧ v ∉ G ∧ q = u + v := by
  let S := support q
  have hp : realVec (hide S r) ∈ project V S := by
    rw [← hide_realVec]
    exact hide_mem _ hr.elementary.mem
  obtain ⟨t, ht, hs, hn⟩ := conformalOutside (unit_project hV S) hp
    (outsideImage hV hq h0 hr.elementary.mem hne)
  obtain ⟨u, hu, he⟩ := project_lift hV ht
  have out : u ∉ G := fun h ↦ hn ⟨u, ⟨h, hu.elementary.mem⟩, he⟩
  have intersect : ∃ j, q j ≠ 0 ∧ u j ≠ 0 := by
    by_contra! no
    have he' : hide S u = u := by
      ext j
      by_cases hj : j ∈ S
      · rw [hide_of_mem _ hj, no j hj]
      · exact hide_of_notMem _ hj
    have eq : u = t := he'.symm.trans he
    have hsub : support (realVec u) ⊆ support (realVec r) := by
      rw [support_realVec, support_realVec, eq]
      rw [hide_support] at hs
      exact hs.trans Set.sdiff_subset
    exact hu.elementary.ne (elementary_zero hr.elementary hu.elementary.mem hsub
      (show realVec r i ≠ 0 by simpa using hi') (by simp [no i hi]))
  obtain ⟨j, hj, hj'⟩ := intersect
  have h₁ := abs_le.mp (hV.unit _ hq j)
  have h₂ := abs_le.mp (hV.unit _ hu j)
  have ht' : Circuit (project V S) (hide S u) := by rwa [he]
  have choose : ∃ w, Circuit V w ∧ w ∉ G ∧ w j = q j ∧
      Circuit (project V S) (hide S w) := by
    rcases (show u j = q j ∨ -(u j) = q j by omega) with e | e
    · exact ⟨u, hu, out, e, ht'⟩
    · exact ⟨-u, hu.neg, by simpa using out, e, by rw [hide_neg]; exact ht'.neg⟩
  obtain ⟨w, hw, ho, hjw, ht''⟩ := choose
  refine ⟨q - w, w, subtractLift hq hw ht'' hj hjw, hw, ?_, ho, (sub_add_cancel q w).symm⟩
  intro hm
  exact ho (by simpa using G.sub_mem h0 hm)

/-- Every two active positions lie in a common circuit. Using active
positions allows padded restrictions without discarding zero rows. -/
def CircuitConnected (V : Submodule ℝ (ι → ℝ)) : Prop :=
  ∀ i j, (∃ z ∈ V, z i ≠ 0) → (∃ z ∈ V, z j ≠ 0) →
    ∃ q, Circuit V q ∧ q i ≠ 0 ∧ q j ≠ 0

theorem outsideAt (hV : UnitSpace V) (hc : CircuitConnected V)
    (hr : Circuit V r) (hne : r ∉ G) (hi : ∃ z ∈ V, z i ≠ 0) :
    ∃ q, Circuit V q ∧ q ∉ G ∧ q i ≠ 0 := by
  obtain ⟨j, hj⟩ := exists_coord hr.elementary.ne
  obtain ⟨q, hq, hqi, hqj⟩ := hc i j hi ⟨_, hr.elementary.mem, hj⟩
  by_cases h : q ∈ G
  · obtain ⟨u, v, hu, hv, hnu, hnv, he⟩ :=
      splitMeeting hV hq hr h hne hqj (by simpa using hj)
    by_cases h' : u i = 0
    · exact ⟨v, hv, hnv, by simpa [he, h'] using hqi⟩
    · exact ⟨u, hu, hnu, h'⟩
  · exact ⟨q, hq, h, hqi⟩

theorem connectedSplit (hV : UnitSpace V) (hc : CircuitConnected V)
    (hq : Circuit V q) (h0 : q ∈ G) (hr : Circuit V r) (hne : r ∉ G) :
    ∃ u v, Circuit V u ∧ Circuit V v ∧ u ∉ G ∧ v ∉ G ∧ q = u + v := by
  obtain ⟨j, hj⟩ := exists_coord hq.elementary.ne
  obtain ⟨t, ht, hn, hjt⟩ := outsideAt hV hc hr hne (i := j) ⟨_, hq.elementary.mem, hj⟩
  exact splitMeeting hV hq ht h0 hn (by simpa using hj) hjt

/-- Appendix B, Step 2. A nontrivial character on a projection of a
connected kernel has a charged circuit with no zero extension on the
discarded coordinates, provided one discarded coordinate is active. -/
theorem projectedOutside (hV : UnitSpace V) (hc : CircuitConnected V)
    {D : Set ι} (hd : ∃ z ∈ V, ∃ j ∈ D, z j ≠ 0)
    (hr : Circuit (project V D) r) (hne : r ∉ G) :
    ∃ q, Circuit (project V D) q ∧ q ∉ G ∧ realVec q ∉ V := by
  obtain ⟨z, hz, j, hj, hjz⟩ := hd
  obtain ⟨i, hi⟩ := exists_coord hr.elementary.ne
  have hi' : i ∉ D := fun h ↦ hi (project_zero hr.elementary.mem h)
  obtain ⟨x, hx, hxe⟩ := mem_project.mp hr.elementary.mem
  have hxi : x i ≠ 0 := by
    rw [← hide_of_notMem x hi', hxe]
    exact hi
  obtain ⟨u, hu, hui, huj⟩ := hc i j ⟨x, hx, hxi⟩ ⟨z, hz, hjz⟩
  have hW := unit_project hV D
  obtain ⟨t, ht, hct, hti⟩ := conformalAt hW.stable (hide_mem D hu.elementary.mem)
    (i := i) (by simpa [hi'] using hui)
  have hout : realVec t ∉ V := by
    intro ht'
    apply ht.elementary.ne
    have hs := hct.subset
    rw [hide_support] at hs
    exact elementary_zero hu.elementary ht' (hs.trans Set.sdiff_subset)
      (show realVec u j ≠ 0 by simpa using huj) (project_zero ht.elementary.mem hj)
  by_cases h : t ∈ G
  · obtain ⟨v, w, hv, hw, hv', hw', he⟩ := splitMeeting hW ht hr h hne hti
      (by simpa using hi)
    by_cases h' : realVec v ∈ V
    · refine ⟨w, hw, hw', fun hw'' ↦ hout ?_⟩
      rw [he, real_add]
      exact V.add_mem h' hw''
    · exact ⟨v, hv, hv', h'⟩
  · exact ⟨t, ht, h, hout⟩

/-- A form of the charged-lift statement expressed without choosing an
exterior coordinate row for the character. -/
theorem chargedProjection (hV : UnitSpace V) (hc : CircuitConnected V)
    {D : Set ι} (hd : ∃ z ∈ V, ∃ j ∈ D, z j ≠ 0)
    {h : ι → ℤ} {p : ℕ} (hp : 0 < p)
    (hn : ∀ v : ι → ℤ, realVec v ∈ V → support v ⊆ D → (p : ℤ) ∣ h ⬝ᵥ v)
    (hne : ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v) :
    ∃ v : ι → ℤ, realVec v ∈ V ∧ ¬ (p : ℤ) ∣ h ⬝ᵥ v ∧
      Circuit (project V D) (hide D v) ∧ realVec (hide D v) ∉ V := by
  obtain ⟨k, _, hk⟩ := characterDescent hV hp hn
  obtain ⟨v, hv, hv'⟩ := hne
  obtain ⟨r, hr, _, hr'⟩ := conformalOutside (unit_project hV D)
    (r := hide D v) (by rw [← hide_realVec]; exact hide_mem D hv)
    (G := neutral p k) (fun h' ↦ hv' ((hk v hv).dvd_iff.mp h'))
  obtain ⟨q, hq, hq', ho⟩ := projectedOutside hV hc hd hr hr'
  obtain ⟨u, hu, he⟩ := project_lift hV hq
  refine ⟨u, hu.elementary.mem, ?_, by rwa [he], by rwa [he]⟩
  intro hm
  apply hq'
  rw [← he]
  exact (hk _ hu.elementary.mem).dvd_iff.mpr hm

end GroupOptimization.TrimodularIP.Representatives
