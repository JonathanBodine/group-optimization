import GeneralDeltaChallenges.SlotAnswer
import GeneralDeltaIP.SlotTable.Results
import GeneralDeltaIP.SlotPreserve.Results

/-! # A feasible guide survives the Boolean selection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

theorem answer : Answer := by
  intro s r n m k g T G Y h
  unfold result
  split
  · rename_i done
    have ok : accepts g T (chosen Y) (fun i ↦ (Y i (chosen Y i)).y) :=
      ⟨fun i ↦ (h _ _).1 (done.1 i),done.2⟩
    exact .inr ⟨_,.inr ⟨_,_,ok,rfl⟩,rfl⟩
  rename_i bad
  refine .inl ⟨?_,rfl⟩
  rintro ⟨b,x,ok,good⟩
  have close (i) := (h i (b i)).2 _ (ok.1 i) (good i)
  refine bad ((tableCorrect Y).mp ⟨b,fun i ↦ (close i).1,?_⟩)
  intro i hi j hj ne
  exact preserve _ _ _ _ (ok.2 i hi j hj ne) (close i).2 (close j).2

end GroupOptimization.GeneralDeltaIP.PathSlots
