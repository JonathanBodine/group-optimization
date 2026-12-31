import GeneralDeltaChallenges.ProtectValue
import GeneralDeltaIP.ClassSpan.Results
import Mathlib.Data.Finset.Max

/-! # Preserving nonvanishing simultaneously at every cost threshold -/

namespace GroupOptimization.GeneralDeltaIP.PolyHit

open Finset Function

variable {I V K : Type} [DecidableEq I] [AddCommGroup K]
  {T : (I → Finset V) → K} {D : I → Finset V}

/-- Replace one coordinate at a time, preserving the nonzero value condition. -/
private theorem reselect [Fintype I] (P : I → Finset V → Prop) (nz : T D ≠ 0)
    (step : ∀ X i, X i = D i → T X ≠ 0 → ∃ Y, P i Y ∧ T (update X i Y) ≠ 0) :
    ∃ Z, (∀ i, P i (Z i)) ∧ T Z ≠ 0 := by
  suffices aux : ∀ F : Finset I,
      ∃ Z, (∀ i ∈ F, P i (Z i)) ∧ (∀ i ∉ F, Z i = D i) ∧ T Z ≠ 0 by
    obtain ⟨Z, good, _, live⟩ := aux univ
    exact ⟨Z, fun i ↦ good i (mem_univ _), live⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨D, by simp, by simp, nz⟩
  | @insert i F fresh ih =>
    obtain ⟨X, good, old, live⟩ := ih
    obtain ⟨Y, ok, val⟩ := step X i (old i fresh) live
    refine ⟨update X i Y, ?_, ?_, val⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | mem
      · rwa [update_self]
      · rw [update_of_ne (ne_of_mem_of_not_mem mem fresh)]
        exact good _ mem
    · intro j hj
      simp only [mem_insert, not_or] at hj
      rw [update_of_ne hj.1, old _ hj.2]

private theorem sum_slot (add : SeparateSum T) (X : I → Finset V) (i : I) (A : Finset V) :
    T (update X i A) = ∑ x ∈ A, T (update X i {x}) := by
  simpa using add (update X i A) i

variable [DecidableEq V]

private def profile (P : Finset (Finset V)) (v : V) : Finset (Finset V) :=
  P.filter (fun S ↦ v ∈ S)

private theorem profile_eq {P : Finset (Finset V)} {v w : V} :
    profile P v = profile P w ↔ ∀ S ∈ P, (v ∈ S ↔ w ∈ S) := by
  constructor
  · intro e S hS
    simpa [profile, hS] using (show S ∈ profile P v ↔ S ∈ profile P w by rw [e])
  · intro h
    ext S
    simp only [profile, mem_filter]
    exact and_congr_right (h S)

private theorem restrict_profile {P Q : Finset (Finset V)} (le : P ⊆ Q) {v w : V}
    (same : profile Q v = profile Q w) : profile P v = profile P w :=
  profile_eq.mpr fun S hS ↦ profile_eq.mp same S (le hS)

private def cells (D : I → Finset V) (P : I → Finset (Finset V)) (m : I → V) :
    I → Finset V :=
  fun i ↦ (D i).filter (fun x ↦ profile (P i) x = profile (P i) (m i))

/-- Every old class is a disjoint union of new classes. The new marks are
chosen within the old classes, so all coarser profiles stay unchanged. -/
private theorem refine_marks [Fintype I] (add : SeparateSum T) {P Q : I → Finset (Finset V)}
    (le : ∀ i, P i ⊆ Q i) {m : I → V} (nz : T (cells D P m) ≠ 0) :
    ∃ n : I → V, (∀ i, n i ∈ cells D P m i) ∧ T (cells D Q n) ≠ 0 := by
  let ok := fun i (Y : Finset V) ↦ ∃ v ∈ cells D P m i,
    Y = (D i).filter (fun x ↦ profile (Q i) x = profile (Q i) v)
  have step : ∀ X i, X i = cells D P m i → T X ≠ 0 →
      ∃ Y, ok i Y ∧ T (update X i Y) ≠ 0 := by
    intro X i old live
    have maps : ∀ x ∈ X i, profile (Q i) x ∈ (X i).image (profile (Q i)) :=
      fun _ hx ↦ mem_image_of_mem _ hx
    rw [add X i, ← sum_fiberwise_of_maps_to maps] at live
    obtain ⟨p, hp, nonzero⟩ := exists_ne_zero_of_sum_ne_zero live
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hp
    rw [old] at hv nonzero
    refine ⟨_, ⟨v, hv, rfl⟩, ?_⟩
    have eq : (cells D P m i).filter (fun x ↦ profile (Q i) x = profile (Q i) v) =
        (D i).filter (fun x ↦ profile (Q i) x = profile (Q i) v) := by
      ext x
      simp only [cells, mem_filter]
      exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦
        ⟨⟨h.1, (restrict_profile (le i) h.2).trans (mem_filter.mp hv).2⟩, h.2⟩⟩
    rw [eq] at nonzero
    rw [sum_slot add]
    exact nonzero
  obtain ⟨Z, good, live⟩ := reselect ok nz step
  choose n member eq using good
  exact ⟨n, member, (show Z = cells D Q n from funext eq) ▸ live⟩

variable [Fintype I]

/-- Insert cost levels in increasing order. For a threshold above the
last inserted level all tests are active, while below it the old marks
and new marks determine identical classes. -/
private theorem all_levels (L : I → Finset (Finset V)) (c : I → Finset V → ℚ)
    (add : SeparateSum T) (nz : T D ≠ 0) :
    ∃ m : I → V, (∀ i, m i ∈ D i) ∧ ∀ t : ℚ,
      T (cells D (fun i ↦ (L i).filter (fun S ↦ c i S ≤ t)) m) ≠ 0 := by
  let tests := fun (R : Finset ℚ) (t : ℚ) i ↦
    (L i).filter (fun S ↦ c i S ∈ R ∧ c i S ≤ t)
  have levels : ∀ R : Finset ℚ, ∃ m : I → V, (∀ i, m i ∈ D i) ∧ ∀ t : ℚ,
      T (cells D (tests R t) m) ≠ 0 := by
    intro R
    induction R using Finset.strongInductionOn with
    | _ R ih =>
      rcases R.eq_empty_or_nonempty with rfl | ne
      · have inhabited : ∀ i, (D i).Nonempty := by
          intro i
          by_contra! empty
          apply nz
          rw [add D i, empty, sum_empty]
        choose m hm using inhabited
        refine ⟨m, hm, fun t ↦ ?_⟩
        have eq : cells D (tests ∅ t) m = D := by
          funext i
          simp [cells, profile, tests]
        rwa [eq]
      let r := R.max' ne
      have hr : r ∈ R := max'_mem _ _
      obtain ⟨m, _, old⟩ := ih _ (erase_ssubset hr)
      have le : ∀ i, tests (R.erase r) r i ⊆ tests R r i := by
        intro i S hS
        obtain ⟨mem, h, lt⟩ := mem_filter.mp hS
        exact mem_filter.mpr ⟨mem, mem_of_mem_erase h, lt⟩
      obtain ⟨n, inside, live⟩ := refine_marks add le (old r)
      refine ⟨n, fun i ↦ (mem_filter.mp (inside i)).1, ?_⟩
      intro t
      rcases le_or_gt r t with hi | lt
      · have eq : tests R t = tests R r := by
          funext i
          ext S
          simp only [tests, mem_filter]
          exact ⟨fun h ↦ ⟨h.1, h.2.1, le_max' R _ h.2.1⟩,
            fun h ↦ ⟨h.1, h.2.1, h.2.2.trans hi⟩⟩
        rwa [eq]
      · have eq : tests R t = tests (R.erase r) t := by
          funext i
          ext S
          simp only [tests, mem_filter, mem_erase]
          exact ⟨fun h ↦ ⟨h.1, ⟨(h.2.2.trans_lt lt).ne, h.2.1⟩, h.2.2⟩,
            fun h ↦ ⟨h.1, h.2.1.2, h.2.2⟩⟩
        have sub : ∀ i, tests (R.erase r) t i ⊆ tests (R.erase r) r i := by
          intro i S hS
          obtain ⟨mem, h, low⟩ := mem_filter.mp hS
          exact mem_filter.mpr ⟨mem, h, low.trans lt.le⟩
        have preserve : cells D (tests R t) n = cells D (tests (R.erase r) t) m := by
          rw [eq]
          funext i
          simp only [cells, restrict_profile (sub i) (mem_filter.mp (inside i)).2]
        rw [preserve]
        exact old t
  let R := univ.biUnion (fun i ↦ (L i).image (c i))
  obtain ⟨m, member, live⟩ := levels R
  refine ⟨m, member, ?_⟩
  intro t
  have eq : tests R t = fun i ↦ (L i).filter (fun S ↦ c i S ≤ t) := by
    funext i
    ext S
    simp only [tests, mem_filter]
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦
      ⟨h.1, mem_biUnion.mpr ⟨i, mem_univ _, mem_image_of_mem _ h.1⟩, h.2⟩⟩
  rw [← eq]
  exact live t

/-- Restrict the singleton weights to `H i`. On the marked class this has
no effect, and on any other set it evaluates on the intersection. -/
theorem protectValue : ProtectValue := by
  intro I V K _ _ _ _ D L c T empty full sub join meet nn sm add nz
  obtain ⟨m, member, live⟩ := all_levels L c add nz
  refine ⟨m, member, ?_⟩
  intro t H low high hH cost marks
  apply reselect (fun i Y ↦ Y ∈ L i ∧ Y ⊆ H i ∧ c i Y ≤ 3 * t) (live t)
  intro X i old nonzero
  let f := fun x ↦ if x ∈ H i then T (update X i {x}) else 0
  have eval : ∀ A : Finset V, ∑ x ∈ A, f x = T (update X i (A ∩ H i)) := by
    intro A
    rw [sum_slot add]
    have eq : A ∩ H i = A.filter (fun x ↦ x ∈ H i) := by ext; simp
    rw [eq, sum_filter]
  by_contra none
  have vanish : ∀ S ∈ L i, c i S ≤ 2 * t → ∑ x ∈ S, f x = 0 := by
    intro S hS bound
    rw [eval]
    by_contra keep
    refine none ⟨S ∩ H i, ⟨meet _ _ hS _ (hH i), inter_subset_right, ?_⟩, keep⟩
    linarith only [bound, cost i, sm i S hS _ (hH i), nn i _ (join i S hS _ (hH i))]
  have zero := classSpan (D i) (L i) (c i) t (empty i) (full i) (sub i) (join i)
    (meet i) (nn i) (sm i) (low i) (high i) f vanish (m i) (member i)
  have eq : X i = (D i).filter
      (fun x ↦ ∀ S ∈ L i, c i S ≤ t → (x ∈ S ↔ m i ∈ S)) := by
    rw [old]
    ext x
    simp [cells, profile_eq]
  have incl : X i ⊆ H i := by
    rw [eq]
    exact fun x hx ↦ ((mem_filter.mp hx).2 _ (hH i) (cost i)).mpr (marks i)
  rw [← eq, eval, inter_eq_left.mpr incl, update_eq_self] at zero
  exact nonzero zero

end GroupOptimization.GeneralDeltaIP.PolyHit
