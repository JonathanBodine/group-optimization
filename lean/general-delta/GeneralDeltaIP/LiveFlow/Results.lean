import GeneralDeltaChallenges.FlowPacking

/-!
# Extracting a binary circulation from a live set of arcs

On a smallest live subset every choice of successors is a permutation,
since its image is itself live. Reindexing by this permutation equates
the outgoing and incoming flows of the indicator at each vertex.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

theorem permuting_successors {ι : Type} [DecidableEq ι] {D : Digraph ι}
    {A : Finset ι} (h : Live D A) :
    ∃ S ⊆ A, S.Nonempty ∧ ∃ f : ι → ι, S.image f = S ∧ ∀ i ∈ S, D.Adj i (f i) := by
  classical
  let choices := A.powerset.filter (Live D)
  obtain ⟨S, hS, best⟩ := choices.exists_min_image Finset.card
    ⟨A, mem_filter.mpr ⟨mem_powerset.mpr subset_rfl, h⟩⟩
  obtain ⟨sub, live⟩ := mem_filter.mp hS
  have le := mem_powerset.mp sub
  let f (i : ι) := if hi : i ∈ S then (live.2 i hi).choose else i
  have step (i) (hi : i ∈ S) : f i ∈ S ∧ D.Adj i (f i) := by
    simp only [f, dite_eq_left hi]
    exact (live.2 i hi).choose_spec
  have range : S.image f ⊆ S := image_subset_iff.mpr fun i hi ↦ (step i hi).1
  have hr : Live D (S.image f) :=
    ⟨live.1.image f, fun i hi ↦ ⟨f i, mem_image_of_mem _ (range hi), (step i (range hi)).2⟩⟩
  have size := best (S.image f) (mem_filter.mpr ⟨mem_powerset.mpr (range.trans le), hr⟩)
  exact ⟨S, le, live.1, f, eq_of_subset_of_card_le range size, fun i hi ↦ (step i hi).2⟩

theorem live_flow {V : Type} [DecidableEq V] {N h : ℕ} {tail head : Fin N → V}
    {F : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} (flow : FlowSystem tail head T)
    {A : Finset (Fin N)} (live : Live (consecutive tail head F) A) :
    ∃ x, PositiveWord T F x ∧ On A x := by
  obtain ⟨S, sa, ⟨j, hj⟩, f, perm, step⟩ := permuting_successors live
  have sf : S ⊆ F := fun i hi ↦ (step i hi).1
  let x : Fin N → ℤ := fun i ↦ if i ∈ S then 1 else 0
  have on {U : Finset (Fin N)} (le : S ⊆ U) : On U x :=
    fun i hi ↦ ite_eq_right (fun h ↦ hi (le h))
  have bin (i) : x i = 0 ∨ x i = 1 := by by_cases hi : i ∈ S <;> simp [x, hi]
  have nz : x ≠ 0 := by
    intro eq
    have := congrFun eq j
    simp [x, hj] at this
  refine ⟨x, ⟨on sf, bin, (flow x bin).mpr ?_, nz⟩, on sa⟩
  intro v
  have restrict (g : Fin N → V) :
      (∑ i, if g i = v then x i else 0) = ∑ i ∈ S, if g i = v then (1 : ℤ) else 0 := by
    rw [← sum_subset (subset_univ S) (fun i _ hi ↦ by simp [x, hi])]
    exact sum_congr rfl fun i hi ↦ by simp [x, hi]
  rw [restrict tail, restrict head]
  have inj : Set.InjOn f S := card_image_iff.mp (congrArg Finset.card perm)
  calc
    _ = ∑ i ∈ S.image f, if tail i = v then (1 : ℤ) else 0 := by rw [perm]
    _ = _ := by
      rw [sum_image inj]
      exact sum_congr rfl fun i hi ↦ by rw [(step i hi).2]

end GroupOptimization.GeneralDeltaIP.Packing
