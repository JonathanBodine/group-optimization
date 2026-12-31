import GeneralDeltaChallenges.LinkedDisk
import GeneralDeltaIP.SquareTestFaces.Results
import GeneralDeltaIP.InteriorStars.Basic

/-! # Tracing the four oriented sides, including each corner once -/

namespace GroupOptimization.GeneralDeltaIP.LinkedTest

open Relations PairRepair SquareTest

variable {n : ℕ}

private theorem step {i j : Fin (n+1)} (h : i.val + 1 = j.val) : after n i = j := by
  cases i using Fin.lastCases with
  | last => simp at h; omega
  | cast i => simp [after, Fin.ext_iff, ← h]

private theorem next_slot (s : Fin 4) (t : Fin n) :
    after (4*n+3) (slot s t.castSucc) = slot s t.succ := by
  apply step
  change (slot s t.castSucc).val + 1 = (slot s t.succ).val
  rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
  simp [Nat.add_assoc]

private theorem last_slot (s : Fin 4) :
    after (4*n+3) (slot s (Fin.last n)) = slot (after 3 s) 0 := by
  cases s using Fin.lastCases with
  | last =>
    have last : slot (Fin.last 3) (Fin.last n) = Fin.last (4*n+3) := by
      apply Fin.ext
      rw [(rimLabels.2 _ _).2.2]
      simp
      omega
    rw [last]
    simp only [after, Fin.lastCases_last]
    symm
    apply Fin.ext
    rw [(rimLabels.2 _ _).2.2]
    simp
  | cast s =>
    apply step
    change (slot s.castSucc (Fin.last n)).val + 1 = (slot (after 3 s.castSucc) (0 : Fin (n+1))).val
    rw [(rimLabels.2 _ _).2.2, (rimLabels.2 _ _).2.2]
    simp [after, Nat.add_mul, Nat.add_assoc]

private def finish (s : Fin 4) (t : Fin (n+1)) : Grid.Vertex (n+1) :=
  ![(t.succ,0),(Fin.last _,t.succ),(t.rev.castSucc,Fin.last _),(0,t.rev.castSucc)] s

private theorem at_slot (s : Fin 4) (t : Fin (n+1)) :
    boundary (slot s t) = start s t := by
  simp [boundary, slot, Function.uncurry]

private theorem arrive (s : Fin 4) (t : Fin (n+1)) :
    boundary (n := n) (after (4*n+3) (slot s t)) = finish s t := by
  cases t using Fin.lastCases with
  | last =>
    rw [last_slot, at_slot]
    fin_cases s <;> simp [finish, start, after] <;> rfl
  | cast i =>
    rw [next_slot, at_slot]
    fin_cases s <;> simp [finish, start, Fin.ext_iff, Fin.val_rev] <;> omega

theorem traceBoundary : Trace := by
  intro n x
  funext i
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective (show Rim n from i)
  change x (boundary (slot s t)) + x (boundary (after (4*n+3) (slot s t))) =
    Grid.difference (n+1) x (rimEdge (slot s t))
  rw [at_slot, arrive, (rimLabels.2 _ _).1, Interior.value]
  fin_cases s <;> first | rfl | exact add_comm _ _

theorem boundaryInj : BoundaryInj := by
  intro n a b eq
  obtain ⟨⟨s,t⟩,rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨u,v⟩,rfl⟩ := finProdFinEquiv.surjective b
  change boundary (slot s t) = boundary (slot u v) at eq
  rw [at_slot, at_slot] at eq
  apply congrArg finProdFinEquiv
  fin_cases s <;> fin_cases u <;> simp [start] at eq ⊢ <;>
    first | exact eq | (simp only [Fin.ext_iff, Fin.val_rev, Fin.val_castSucc,
      Fin.val_succ, Fin.val_last, Fin.val_zero] at eq; omega)

end GroupOptimization.GeneralDeltaIP.LinkedTest
