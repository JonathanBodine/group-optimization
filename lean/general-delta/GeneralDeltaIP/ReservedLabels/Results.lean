import GeneralDeltaChallenges.ReservedLabels

/-!
# Restoring labels in a reserved group of arms

For a partial sumset `S`, adding the next choice set `A` includes a
translate of `S` for every element of `A`. If cardinality does not grow,
all these translates coincide. Their differences then stabilize the
new sumset, which permits each required label correction.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset
open scoped Pointwise

variable {G ι : Type} [AddCommGroup G]

/-- Splitting the sum of a fixed lift and each private word into a pair
of lifts at the requested trace supplies the generation hypothesis.
Subtract the pair obtained for the zero private label. -/
theorem paired_labels {A P : Set G} {b : G} (zero : 0 ∈ P)
    (pairs : ∀ p ∈ P, ∃ u ∈ A, ∃ v ∈ A, u + v = b + p) :
    AddSubgroup.closure P ≤ AddSubgroup.closure {x | ∃ u ∈ A, ∃ v ∈ A, x = u - v} := by
  obtain ⟨u, hu, v, hv, ref⟩ := pairs 0 zero
  rw [add_zero] at ref
  apply (AddSubgroup.closure_le _).mpr
  intro p hp
  obtain ⟨s, hs, t, ht, eq⟩ := pairs p hp
  have diff : p = (s - u) + (t - v) := by
    rw [sub_add_sub_comm, eq, ref, add_comm, add_sub_cancel_right]
  rw [diff]
  exact AddSubgroup.add_mem _ (AddSubgroup.subset_closure ⟨s, hs, u, hu, rfl⟩)
    (AddSubgroup.subset_closure ⟨t, ht, v, hv, rfl⟩)

variable [Fintype G] {D : AddSubgroup G}

private theorem fixed_sumset {A S : Set G}
    (gen : D ≤ AddSubgroup.closure {x | ∃ u ∈ A, ∃ v ∈ A, x = u - v})
    (small : (A + S).ncard ≤ S.ncard) : D ≤ AddAction.stabilizer G (A + S) := by
  have fill (u : G) (hu : u ∈ A) : u +ᵥ S = A + S := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_
    · exact Set.vadd_set_subset_iff.mpr fun _ hs ↦ Set.add_mem_add hu hs
    rwa [Set.ncard_vadd_set]
  apply gen.trans
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, hu, v, hv, rfl⟩
  apply AddAction.mem_stabilizer_iff.mpr
  calc
    (u - v) +ᵥ (A + S) = (u - v) +ᵥ (v +ᵥ S) := by rw [fill v hv]
    _ = A + S := by rw [← add_vadd, sub_add_cancel, fill u hu]

private theorem reach_or_grow (A : ι → Set G) (a : ι → G) (ha : ∀ i, a i ∈ A i)
    (gen : ∀ i, D ≤ AddSubgroup.closure {x | ∃ u ∈ A i, ∃ v ∈ A i, x = u - v})
    {d : G} (hd : d ∈ D) (s : Finset ι) :
    (∑ i ∈ s, a i) + d ∈ ∑ i ∈ s, A i ∨ s.card < (∑ i ∈ s, A i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    right
    rw [card_empty, sum_empty]
    change 0 < ({0} : Set G).ncard
    simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi]
    rcases ih with reach | grow
    · left
      rw [add_assoc]
      exact Set.add_mem_add (ha i) reach
    rcases lt_or_ge (∑ j ∈ s, A j).ncard (A i + ∑ j ∈ s, A j).ncard with more | small
    · exact Or.inr (lt_of_le_of_lt grow more)
    have stable := AddAction.mem_stabilizer_iff.mp (fixed_sumset (gen i) small hd)
    have ref := (Set.mem_finsetSum s A _).mpr ⟨a, fun {j} _ ↦ ha j, rfl⟩
    left
    rw [← stable]
    exact Set.mem_vadd_set.mpr ⟨_, Set.add_mem_add (ha i) ref, add_comm _ _⟩

theorem reservedLabels : ReservedLabels := by
  intro G ι _ _ _ D A a ha gen many d hd
  have bound : (∑ i, A i).ncard ≤ (univ : Finset ι).card := by
    rw [card_univ]
    exact (Set.ncard_le_card _).trans (by simpa using many)
  have reach := (reach_or_grow A a ha gen hd univ).resolve_right bound.not_gt
  obtain ⟨f, hf, eq⟩ := (Set.mem_fintype_sum A _).mp reach
  exact ⟨f, hf, eq⟩

end GroupOptimization.GeneralDeltaIP.Gain
