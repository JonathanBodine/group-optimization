import GeneralDeltaChallenges.CliqueBasis
import GeneralDeltaIP.FlagChain.Results

/-! # Greedily absorbing columns with three or more uncovered rows

Each step adds at most h rows and gives a nonregular layer on the
labels supported by the rows so far. The flag bound limits these steps.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Function Binary

theorem greedy_of_grade (grade : FanoGrade) : Greedy := by
  classical
  intro M ι _ _ _ U A k h shows complete budget width
  by_contra! fail
  have step (S : Set M) : ∃ T : Set M, S ⊆ T ∧ T.ncard ≤ S.ncard + h ∧
      (S.ncard ≤ k*h → ¬ Regular (Flag.grade U (labelsOn A S) (labelsOn A T))) := by
    by_cases small : S.ncard ≤ k*h
    · obtain ⟨e,large⟩ := fail S small
      refine ⟨S ∪ support (A.col e),Set.subset_union_left,?_,fun _ ↦ ?_⟩
      · exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (width e) _)
      exact grade U A shows complete S e large
    exact ⟨S,Set.Subset.rfl,Nat.le_add_right _ _,fun h ↦ (small h).elim⟩
  choose nextS sub size bad using step
  let F : ℕ → Set M := Nat.rec ∅ (fun _ S ↦ nextS S)
  have mono : Monotone F := monotone_nat_of_le_succ fun i ↦ sub (F i)
  have bound (i : ℕ) : (F i).ncard ≤ i*h := by
    induction i with
    | zero => simp [F]
    | succ i ih =>
      rw [Nat.succ_mul]
      exact (size (F i)).trans (Nat.add_le_add_right ih _)
  have labels : Monotone (fun i ↦ labelsOn A (F i)) :=
    fun _ _ le _ he ↦ Set.Subset.trans he (mono le)
  have many := Flag.chain_le U _ (k+1) labels fun i hi ↦
    bad (F i) ((bound i).trans (Nat.mul_le_mul_right h (Nat.le_of_lt_succ hi)))
  omega

end GroupOptimization.GeneralDeltaIP.Clique
