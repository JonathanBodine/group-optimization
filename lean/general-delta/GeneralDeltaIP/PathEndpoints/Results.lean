import GeneralDeltaChallenges.PathTape
import GroupOptimization.Minimization.Selection
import GroupOptimization.Minimization.Vectors

/-! # Recovering the four endpoint arrays from tape numerators -/

namespace GroupOptimization.GeneralDeltaIP.PathTest

open GroupSFM GroupSFM.Machine TreePaths IntegerTape
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}

private theorem split {x y : Ω → List ℚ}
    (left : SP E (fun i ↦ .idx (x i).length))
    (right : SP E (fun i ↦ .idx (y i).length))
    (all : SP E (fun i ↦ numbers (x i ++ y i))) :
    SP E (fun i ↦ numbers (x i)) ∧ SP E (fun i ↦ numbers (y i)) := by
  constructor
  · refine left.vec fun _ l j ↦ ?_
    let p (i : Steps fun i ↦ (x i).length) : Fin (x i.1 ++ y i.1).length :=
      ⟨i.2.val, by rw [List.length_append]; exact Nat.lt_add_right _ i.2.isLt⟩
    refine ((all.pull l).get (i := p) j).congr fun i ↦ ?_
    simp [p,List.getElem_append_left i.2.isLt]
  · refine right.vec fun _ l j ↦ ?_
    let p (i : Steps fun i ↦ (y i).length) : Fin (x i.1 ++ y i.1).length :=
      ⟨(x i.1).length + i.2.val, by rw [List.length_append]; exact Nat.add_lt_add_left i.2.isLt _⟩
    refine ((all.pull l).get (i := p) ((left.pull l).add j)).congr fun i ↦ ?_
    simp [p,List.getElem_append_right]

private theorem recover {a : ∀ i, Fin (n i) → Fin (m i)}
    (size : SP E (fun i ↦ .idx (m i))) (width : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ numbers (idArray (a i)))) :
    SP E (fun i ↦ points (a i)) := by
  refine width.vec fun _ l j ↦ ?_
  let p (i : Steps n) : Fin (idArray (a i.1)).length :=
    ⟨i.2.val, by simp [idArray]⟩
  have value : SP _ (fun i : Steps n ↦ Value.rat (a i.1 i.2).val) :=
    ((data.pull l).get (i := p) j).congr fun i ↦ by simp [p,idArray]
  have ex (i : Steps n) : ∃ k : Fin (m i.1), k = a i.1 i.2 := ⟨_,rfl⟩
  refine ((size.pull l).selectIndex (R := fun i k ↦ k = a i.1 i.2) ex ?_).congr fun i ↦ ?_
  · intro _ h k
    exact (k.castQ.eqQ (value.pull h)).iff fun _ ↦ by simp [Fin.ext_iff]
  · rw [pick_spec (ex i)]

theorem endpoints_ok : Endpoints := by
  intro Ω E r n T P rows cols all
  have m := rows.add (Run.const E 1)
  have last := split (x := fun i ↦ idArray (T i).tail ++ idArray (T i).head ++ idArray (P i).tail)
    (y := fun i ↦ idArray (P i).head) (by simpa [idArray] using rows.add (rows.add cols))
    (by simpa [idArray] using cols) all
  have mid := split (x := fun i ↦ idArray (T i).tail ++ idArray (T i).head)
    (y := fun i ↦ idArray (P i).tail) (by simpa [idArray] using rows.add rows)
    (by simpa [idArray] using cols) last.1
  have first := split (x := fun i ↦ idArray (T i).tail) (y := fun i ↦ idArray (T i).head)
    (by simpa [idArray] using rows) (by simpa [idArray] using rows) mid.1
  exact ((recover m rows first.1).both (recover m rows first.2)).both
    ((recover m cols mid.2).both (recover m cols last.2))

end GroupOptimization.GeneralDeltaIP.PathTest
