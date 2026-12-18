import OAI.Optimization.LinearProgramming.PriceGame.LearningGenerationCost

namespace OAI
namespace Optimization
namespace LinearProgramming
namespace PriceGame
namespace Learning
namespace GenerationCost

open ExactQuantumFactoring.BitStackProgram
open ExactQuantumFactoring.BitStackProgram.Procedure

variable {α : Type}

/-- An unbounded initial interval, or a predecessor and its equality bit. -/
abbrev RawCell (α : Type) := Unit ⊕ (α × Bool)

def rawCellCode (ea : α → List Bool) : RawCell α → List Bool :=
  sumCode emptyCode (prodCode ea boolCode)

def rowChoices (row : List α) : List (RawCell α) :=
  Sum.inl () :: row.flatMap (fun x => [Sum.inr (x, false), Sum.inr (x, true)])

private noncomputable def taggedP (ea : α → List Bool) (b : Bool) :
    Procedure ea (rawCellCode ea) (fun x => Sum.inr (x, b)) := by
  let pair := (identity ea).pair (constant ea boolCode b)
  let tag : Procedure (prodCode ea boolCode) (rawCellCode ea) Sum.inr :=
    (prepend (prodCode ea boolCode) [true]).result (by intro x; rfl)
  exact tag.comp pair

/-- The two threshold choices are produced by a program, including the
cost of serializing the input threshold twice. -/
noncomputable def rowChoicesP (ea : α → List Bool) (da : α) :
    Procedure (listCode ea) (listCode (rawCellCode ea)) rowChoices := by
  let er := rawCellCode ea
  let last := (listCons er).comp ((taggedP ea true).pair (constant ea (listCode er) []))
  let pair := (listCons er).comp ((taggedP ea false).pair last)
  let allRows := (flattenP er (.inl ())).comp (listMap da [] pair)
  exact ((listCons er).comp ((constant (listCode ea) er (.inl ())).pair allRows)).congrFun
    (by intro row; rfl)

/-- The finite list of price-comparison codes produced on any threshold history.
The cap also bounds work on histories with extra feature rows. -/
def historicalCodes (cap : ℕ) (history : List (List α)) : List (List (RawCell α)) :=
  boundedProduct (RawCell α) cap (history.map rowChoices)

/-- A genuine finite binary-stack machine, including all its list operations
and a polynomial clock, for a fixed number of features. -/
noncomputable def historicalCodesP (ea : α → List Bool) (da : α) (cap : ℕ) :
    Procedure (listCode (listCode ea)) (listCode (listCode (rawCellCode ea)))
      (historicalCodes (α := α) cap) :=
  (boundedProductP (rawCellCode ea) (.inl ()) cap).comp (listMap [] [] (rowChoicesP ea da))

def wireCell {s : Finset ℚ} : Cells.Cell s → RawCell ℚ
  | none => .inl ()
  | some (θ, b) => .inr (θ.val, b)

/-- A deterministic wire ordering for the compact coordinate-pair histories. -/
def historyRows {n : ℕ} (s : Experts.Feature n → Finset ℚ) : List (List ℚ) :=
  (FinEnum.toList (Experts.Feature n)).map fun f => (s f).sort (· ≤ ·)

def serializeCell {n : ℕ} {s : Experts.Feature n → Finset ℚ} (c : Experts.Code s) :
    List (RawCell ℚ) := (FinEnum.toList (Experts.Feature n)).map (fun f => wireCell (c f))

end GenerationCost
end Learning
end PriceGame
end LinearProgramming
end Optimization
end OAI
