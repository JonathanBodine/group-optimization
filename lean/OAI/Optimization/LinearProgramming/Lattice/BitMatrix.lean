import OAI.Optimization.LinearProgramming.Lattice.BitState
import OAI.Optimization.LinearProgramming.Lattice.BitList

/-! Row primitives for the packed integral LLL state. Every read, update and signed
integer operation is a finite Boolean-stack procedure with a verified polynomial clock. -/
namespace OAI
namespace Optimization
namespace LinearProgramming
namespace Lattice
namespace Bit

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

/-- The framed matrix is indexed by binary row numbers and uses an empty default row. -/
noncomputable def rowReadP : Procedure (prodCode Nat.bits intMatrixCode) intRowCode
    (fun z => rowAt z.2 z.1) := listGet intRowCode []

noncomputable def rowSetP : Procedure (prodCode (prodCode Nat.bits intRowCode) intMatrixCode) intMatrixCode
    (fun z => z.2.set z.1.1 z.1.2) := setNthP intRowCode []

theorem readAt_eq_getElem {α : Type} (d : α) (xs : List α) (i : ℕ) (hi : i<xs.length) :
    readAt d xs i = xs[i] := by simp [readAt, List.getElem?_eq_getElem hi]

theorem readAt_set {α : Type} (d x : α) (xs : List α) (i j : ℕ) :
    readAt d (xs.set i x) j = if i=j ∧ i<xs.length then x else readAt d xs j := by
  by_cases hij : i=j
  · subst j
    by_cases hi : i<xs.length
    · simp [readAt,hi]
    · simp [List.set_eq_of_length_le (Nat.le_of_not_gt hi),hi]
  · simp [readAt,hij]

/-- Exchange valid rows. A malformed pair of indices leaves the matrix unchanged. -/
def swapRows (i j : ℕ) (A : IntMatrix) : IntMatrix :=
  if i<A.length ∧ j<A.length then (A.set i (rowAt A j)).set j (rowAt A i) else A

noncomputable def swapRowsP : Procedure (prodCode (prodCode Nat.bits Nat.bits) intMatrixCode)
    intMatrixCode (fun z => swapRows z.1.1 z.1.2 z.2) := by
  let indices := first (prodCode Nat.bits Nat.bits) intMatrixCode
  let rows := second (prodCode Nat.bits Nat.bits) intMatrixCode
  let i := (first Nat.bits Nat.bits).comp indices
  let j := (second Nat.bits Nat.bits).comp indices
  let a := rowReadP.comp (i.pair rows)
  let b := rowReadP.comp (j.pair rows)
  let left := rowSetP.comp ((i.pair b).pair rows)
  let both := rowSetP.comp ((j.pair a).pair left)
  let n := (listLength intRowCode []).comp rows
  let valid := boolAnd.comp ((binaryLt.comp (i.pair n)).pair (binaryLt.comp (j.pair n)))
  exact (conditional valid both rows).congrFun (by
    rintro ⟨⟨i,j⟩,A⟩
    change (if decide (i<A.length) && decide (j<A.length) then _ else _) = _
    by_cases hi : i<A.length <;> by_cases hj : j<A.length <;> simp [swapRows,hi,hj])

@[simp] theorem length_swapRows (i j : ℕ) (A : IntMatrix) : (swapRows i j A).length = A.length := by
  unfold swapRows
  split <;> simp

theorem rowAt_swapRows {A : IntMatrix} {i j : ℕ} (hi : i<A.length) (hj : j<A.length) (k : ℕ) :
    rowAt (swapRows i j A) k = if k=i then rowAt A j else if k=j then rowAt A i else rowAt A k := by
  unfold swapRows
  simp only [hi,hj,and_self,ite_true]
  change readAt _ _ _ = _
  rw [readAt_set,readAt_set]
  by_cases hki : k=i <;> by_cases hkj : k=j <;> simp_all [rowAt,eq_comm]

end Bit
end Lattice
end LinearProgramming
end Optimization
end OAI
