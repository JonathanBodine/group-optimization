import GeneralDeltaChallenges.SignedBranches
import GeneralDeltaIP.SignedPaths.Results

/-! # The cost of travelling between branches -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Signed.ClearBranches

open scoped Classical

variable {V I : Type} {G : Net V} {B : I → Set V}
  {x y : V} {S T : Set V} {b : ZMod 2} {d : ℕ}

def toll (B : I → Set V) : Cost V :=
  fun x y ↦ if ∃ i, x ∈ B i ∧ y ∈ B i then 0 else 1

theorem symmetric (B : I → Set V) (x y : V) : toll B x y = toll B y x := by
  simp only [toll, and_comm]

/-- A trip of zero cost cannot leave the branch where it starts. -/
theorem stays (model : Model G B) {i : I} (p : Trip G (toll B) x y b S d)
    (zero : d = 0) (start : x ∈ B i) : y ∈ B i := by
  induction p with
  | nil => exact start
  | @step x u y a b S d _ _ _ ih =>
    obtain ⟨edge,rest⟩ := Nat.add_eq_zero_iff.mp zero
    have same : ∃ j, x ∈ B j ∧ u ∈ B j := by
      by_contra bad
      simp [toll, bad] at edge
    obtain ⟨j,hx,hu⟩ := same
    have eq : j = i := by
      by_contra ne
      exact Set.disjoint_left.mp (model.apart ne) hx start
    exact ih rest (eq ▸ hu)

theorem positive (model : Model G B) {i j : I} (ne : i ≠ j)
    (p : Trip G (toll B) x y b S d) (hx : x ∈ B i) (hy : y ∈ B j) : 0 < d :=
  Nat.pos_of_ne_zero fun h ↦ Set.disjoint_left.mp (model.apart ne) (stays model p h hx) hy

/-- Follow a clean path in a branch only until its first contact with the target. -/
theorem first {i : I} {w : Cost V} (p : Trip G.clean w x y b S d)
    (sub : S ⊆ B i) (hit : y ∈ T) :
    ∃ z ∈ T, ∃ A ⊆ S, Trip G (toll B) x z 0 A 0 ∧ A ∩ T ⊆ {z} := by
  induction p with
  | nil x => exact ⟨x,hit,{x},Set.Subset.rfl,.nil _,Set.inter_subset_left⟩
  | @step x u y a b S d adj away tail ih =>
    have hx : x ∈ B i := sub (Set.mem_insert _ _)
    by_cases h : x ∈ T
    · exact ⟨x,h,{x},Set.singleton_subset_iff.mpr (Set.mem_insert _ _),.nil _,Set.inter_subset_left⟩
    have sb : S ⊆ B i := Set.Subset.trans (Set.subset_insert _ _) sub
    have free : toll B x u = 0 := by
      simp [toll, show ∃ j, x ∈ B j ∧ u ∈ B j from ⟨i,hx,sb tail.left⟩]
    obtain ⟨z,hz,A,sa,path,meet⟩ := ih sb hit
    have ax : x ∉ A := fun h ↦ away (sa h)
    refine ⟨z,hz,insert x A,Set.insert_subset_insert sa,?_,?_⟩
    · simpa only [adj.2,free,zero_add] using Trip.step adj.1 ax path
    · rintro v ⟨eq | hv,ht⟩
      · exact False.elim (h (eq ▸ ht))
      · exact meet ⟨hv,ht⟩

end GroupOptimization.GeneralDeltaIP.Signed.ClearBranches
