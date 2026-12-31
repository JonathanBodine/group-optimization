import GeneralDeltaChallenges.ReadoutDiagonal

/-! # Counting repeated cycles and ladders by their diagonal readings -/

namespace GroupOptimization.GeneralDeltaIP.Readout

private theorem cycleZero : cycle 0 = 0 := by
  funext e
  rcases e with i | i | i
  · rfl
  · fin_cases i <;> simp [cycle]
  · fin_cases i <;> simp [cycle]

private theorem cycleKernel (w : CycleInput) (zero : cycle w = 0) : w = 0 := by
  have marks : w.1 = 0 := funext fun i ↦ congrFun zero (.inl i)
  refine Prod.ext marks ?_
  change w.2 = 0
  funext i
  have pin := congrFun zero (.inr (.inr i))
  fin_cases i <;> simpa [cycle, marks] using pin

private theorem attachment (v : Bool × Fin 3) (p : Equiv.Perm (Fin 3)) :
    (if v.1 then bottom 0 v.2 else top 0 (p v.2)) = 0 := by
  split
  · generalize v.2 = i
    fin_cases i <;> simp [bottom]
  · generalize p v.2 = i
    fin_cases i <;> simp [top]

private theorem ladderZero (p : Equiv.Perm (Fin 3)) : ladder p 0 = 0 := by
  funext e
  rcases e with i | j | k | v
  · rfl
  · simp [ladder]
  · simp [ladder]
  · simp [ladder, attachment]

private theorem ladderKernel (p : Equiv.Perm (Fin 3)) (w : LadderInput)
    (zero : ladder p w = 0) : w = 0 := by
  have marks : w.1 = 0 := funext fun i ↦ congrFun zero (.inl i)
  refine Prod.ext marks ?_
  change w.2 = 0
  funext v
  simpa [ladder, marks, attachment] using congrFun zero (.inr (.inr (.inr v)))

theorem manyCyclesOf (diag : Diagonal) (bad : CycleBad) : ManyCycles := by
  intro n k f repeated
  apply diag f (fun _ ↦ cycle) _ (fun _ ↦ bad)
  intro i
  refine ⟨cycleZero, cycleKernel, ?_⟩
  intro x later
  exact funext (repeated x i (fun j hj ↦ congrArg Prod.fst (later j hj)))

theorem manyLaddersOf (diag : Diagonal) (bad : LadderBad) : ManyLadders := by
  intro n k f p repeated
  apply diag f (fun i ↦ ladder (p i)) _ (fun i ↦ bad (p i))
  intro i
  refine ⟨ladderZero _, ladderKernel _, ?_⟩
  intro x later
  exact funext (repeated x i (fun j hj ↦ congrArg Prod.fst (later j hj)))

end GroupOptimization.GeneralDeltaIP.Readout
