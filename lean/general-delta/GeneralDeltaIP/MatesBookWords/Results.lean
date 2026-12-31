import GeneralDeltaChallenges.MatesSynchronize
import GeneralDeltaIP.MatesSubsequence.Results
import GeneralDeltaIP.MatesBase.Results

/-! # Synchronizing both letters of each matched pair -/

namespace GroupOptimization.GeneralDeltaIP.Mates

theorem bookWords : BookWords := by
  classical
  intro S T _ _ d n M D k few
  let _ : Fintype (Relations.Bits T) := Fintype.ofFinite _
  let _ : Fintype (Arg T d) := Fintype.ofFinite _
  let _ : Fintype (Arg T d → Relations.Bits (Fin d)) := Fintype.ofFinite _
  let tag (i : ℕ) (u : First (M i)) :=
    (letter (D i) u.val, letter (D i) ((M i).mate u.val))
  obtain ⟨i,j,lt,head,g,e,aligned,same⟩ :=
    pairWords n M k tag (fun i ↦ header (D i)) few
  refine ⟨i,j,lt,g,aligned,head,?_⟩
  intro v
  by_cases h : primary (M i) v
  · let u : First (M i) := ⟨v,h⟩
    change letter (D i) u.val = letter (D j) (g u.val)
    rw [(same u).1]
    exact congrArg Prod.fst (same u).2
  · let u : First (M i) := ⟨(M i).mate v, ((firstSide (M i)).1 v).mpr h⟩
    have back : (M i).mate u.val = v := (M i).twice v
    rw [← back, aligned.paired, (same u).1]
    exact congrArg Prod.snd (same u).2

end GroupOptimization.GeneralDeltaIP.Mates
