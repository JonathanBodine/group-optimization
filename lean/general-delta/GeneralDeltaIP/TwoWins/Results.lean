import GeneralDeltaChallenges.TwoChoice
import GeneralDeltaIP.ReachCode.VisitCode

/-! # Comparing sets of predecessors in the implication graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

theorem winsCode : WinsCode := by
  intro Ω E n A B a b
  refine (a.len.any (R := fun i j ↦ j ∈ A i ∧ j ∉ B i ∧
    ∀ k ∈ B i, k < j → k ∈ A i) ?_).iff fun _ ↦ Iff.rfl
  intro D l j
  have rest : SP D (fun i : Steps n ↦ .bit (decide (∀ k ∈ B i.1, k < i.2 → k ∈ A i.1))) := by
    refine (a.len.pull l).all (R := fun (i : Steps n) k ↦ k ∈ B i.1 → k < i.2 → k ∈ A i.1) fun _ t k ↦ ?_
    exact ((b.pull (t.trans l)).mem k).imp
      (((k.lt (j.pull t)).iff (B := fun i ↦ i.2 < i.1.2) (fun _ ↦ Iff.rfl)).imp
        ((a.pull (t.trans l)).mem k))
  exact ((a.pull l).mem j).conj (((b.pull l).mem j).neg.conj rest)

theorem pastCode {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop}
    {x : ∀ i, Node (Fin (n i))}
    (arcs : SP E (fun i ↦ (literals (n i)).edges (arrows (H i))))
    (key : SP E (fun i ↦ (literals (n i)).key (x i))) :
    SP E (fun i ↦ .mask (past (H i) (x i))) := by
  refine arcs.len.mask fun _ l j ↦ ?_
  have first : SP _ (fun i : Steps (fun i ↦ (literals (n i)).n) ↦
      (literals (n i.1)).key ((literals (n i.1)).e i.2)) :=
    j.congr fun i ↦ by simp [Numbering.key]
  exact (Numbering.canReachCode (arcs.pull l) first (key.pull l)).iff fun _ ↦ by simp [past]

end GroupOptimization.GeneralDeltaIP.TwoChoice
