import GeneralDeltaChallenges.ConsoleAction
import GeneralDeltaIP.SignalGuard.Results

/-! # Composing commands and imposing tests on either boundary -/

namespace GroupOptimization.GeneralDeltaIP.Console

open Signal

theorem act : Act := by
  intro R C S T _ _ P o f G flag hf hg
  constructor
  · have forward := compose P o _ _ _ _ hf.1 hg.1
      (fun _ _ _ _ _ _ h _ k _ ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ forward (by simp) ?_
    intro x z a b
    simp [composite, graph, beforeTest]
  · have backward := compose P o _ _ _ _ hg.2 hf.2
      (fun _ _ _ _ _ _ _ h _ k ↦ h.trans k.symm)
    refine rewriteRule P o _ _ _ _ backward (by simp) ?_
    intro x z a b
    simp [composite, graph, beforeTest, reverseRule]

theorem chain : Chain := by
  intro R C S T _ _ P o f g hf hg
  exact act P o f (graph g) false hf hg

theorem simultaneous : Simultaneous := by
  intro R C S T _ _ P o D H f fin spec
  have change := freeRows P o D false (by simp)
  constructor
  · have forward := Signal.guard P o ∅ H _ _ Set.finite_empty fin change
    refine rewriteRule P o _ _ _ _ forward id ?_
    intro x z a b
    rw [graph, ← spec x z a b]
    simp [guarded, free, and_comm]
  · have backward := Signal.guard P o H ∅ _ _ fin Set.finite_empty change
    refine rewriteRule P o _ _ _ _ backward id ?_
    intro x z a b
    rw [reverseRule, graph, ← spec x z b a]
    simp [guarded, free, and_comm, eq_comm]

theorem restrictStartOf : Restrict := by
  intro R C S T _ _ P o c G hg
  constructor
  · have forward := Signal.guard P o {c} ∅ _ _ (Set.finite_singleton c) Set.finite_empty hg.1
    refine rewriteRule P o _ _ _ _ forward id ?_
    intro x z a b
    simp [guarded, restrictStart]
  · have backward := Signal.guard P o ∅ {c} _ _ Set.finite_empty (Set.finite_singleton c) hg.2
    refine rewriteRule P o _ _ _ _ backward id ?_
    intro x z a b
    simp [guarded, reverseRule, restrictStart]

end GroupOptimization.GeneralDeltaIP.Console
