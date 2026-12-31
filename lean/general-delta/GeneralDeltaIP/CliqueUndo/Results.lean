import GeneralDeltaChallenges.CliqueUndo
import GeneralDeltaIP.CliqueLocate.Results
import GeneralDeltaIP.CliqueUnpin.Results

/-! # Releasing a spanning set of pins at a fixed display budget

Each release costs at most one unit of distance. Apply improvement
immediately, while the remaining pins still specify the same clique.
-/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Block Relations Wing

private theorem release {D b l N n : ℕ} {E : Type} [Fintype E]
    (size : 1 ≤ l) (start : StartAt D b) (improve : Improve D b l N)
    (q : Edge n → E) (pos : 1 ≤ n) (large : N ≤ n)
    (U : Space E) (H : Set E) (cap : WithCap D U) (spec : Specified U q H)
    (total : Total (center U H) q) : Display U (Set.range q) b l := by
  induction H, Set.toFinite H using Set.Finite.induction_on generalizing U with
  | empty =>
    have eq : center U ∅ = U := by ext; simp [mem_center_iff]
    obtain ⟨inj,_,image⟩ := spec
    rw [eq] at image total
    obtain ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,cells,marks⟩ :=
      start U n q cap pos ⟨inj,image,total⟩
    exact ⟨C,M,ic,im,tag,A,W,f,le,cost,ker,cells,fun c ↦ (marks c).trans size⟩
  | @insert e H _ _ ih =>
    have eq : center (center U {e}) H = center U (insert e H) := by
      ext x
      simp only [mem_center_iff,Set.forall_mem_singleton,Set.forall_mem_insert,and_assoc]
    have next : Specified (center U {e}) q H :=
      ⟨spec.1,spec.2.1.mono_right (Set.subset_insert _ _),by rw [eq,spec.2.2]⟩
    have disp := ih _ (pinCap U D {e} cap) next (by rw [eq]; exact total)
    exact improve U n q (insert e H) large cap spec (unpinCost U _ e b l disp)

theorem undo : Undo := by
  intro D b l N size start improve E _ U n q P pos large cap spec
  obtain ⟨H,_,valid,total⟩ := completePins U n q P spec
  exact release size start improve q pos large U H cap valid total

end GroupOptimization.GeneralDeltaIP.Clique
