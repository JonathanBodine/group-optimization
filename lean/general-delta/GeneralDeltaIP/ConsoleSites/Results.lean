import GeneralDeltaChallenges.ConsoleSites
import GeneralDeltaIP.ConsoleAction.Results

/-! # Tests on the site coordinates with the extra coordinates fixed -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Signal

theorem direct : Direct := by
  intro n E C S T _ _ P o D small
  let R : Set (Rows n E) := Sum.inl '' Dᶜ
  have live : R.Nonempty := by
    have ne : D ≠ Set.univ := by
      intro eq
      rw [eq,Set.ncard_univ,Nat.card_fin] at small
      exact lt_irrefl _ small
    obtain ⟨i,hi⟩ := not_forall.mp (mt Set.eq_univ_of_forall ne)
    exact ⟨.inl i,i,hi,rfl⟩
  have run := freeRows P o R true (fun _ ↦ live)
  refine ⟨free R, ⟨run, rewriteRule P o _ _ _ _ run id ?_⟩, ?_, ?_⟩
  · intro x z a b
    simp [free, reverseRule, eq_comm]
  · intro x z a b h
    funext e
    exact h (.inr e) (by simp [R])
  · intro x z a b left right
    constructor
    · intro h i hi
      exact (h (.inl i) (by simp [R,hi])).symm
    · rintro agree (i | e) off
      · have hi : i ∈ D := by simpa [R] using off
        exact (agree i hi).symm
      · exact congrFun (right.trans left.symm) e

theorem mirror : Mirror := by
  rintro n E C S T _ _ P o q ⟨G,run,fixed,read⟩
  exact ⟨reverseRule G, ⟨run.2,run.1⟩, fun x z a b h ↦ (fixed x z b a h).symm,
    fun x z a b left right ↦ read x z b a right left⟩

theorem pull : Pull := by
  rintro n E C S T _ _ P o f q r ⟨cmd,exec,step⟩ ⟨G,run,fixed,read⟩ spec
  refine ⟨beforeTest cmd G, act P o cmd G true exec run, ?_, ?_⟩
  · intro x z a b h
    exact (fixed x z _ b h).trans (step x z a).1
  · intro x z a b left right
    have update := step x z a
    exact (read x z _ b (update.1.trans left) right).trans
      (spec _ _ _ (update.2 left))

theorem guardSites : Console.Guard := by
  rintro n E C S T _ _ P o linked q ⟨G,run,fixed,read⟩ i j adj
  obtain ⟨c,_,_,test⟩ := linked i j adj
  exact ⟨restrictStart P o c G, restrictStartOf P o c G run,
    fun x z a b h ↦ fixed x z a b h.2,
    fun x z a b left right ↦ and_congr (test x z a left) (read x z a b left right)⟩

end GroupOptimization.GeneralDeltaIP.Console
