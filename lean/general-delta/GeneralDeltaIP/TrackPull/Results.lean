import GeneralDeltaChallenges.TrackPull

/-! # Collapsing a subdivided graph around one selected step per path -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open BoxGrid Subdivision Relations

variable {E V : Type} {a z : E → V} {D : E → ℕ} {c : (i : E) → Fin (D i + 1)}

private theorem pull_source (a z : E → V) (i : E) (j : Fin (D i + 1)) :
    pull a z D c (source a D ⟨i,j⟩) = if j ≤ c i then a i else z i := by
  cases j using Fin.cases with
  | zero => simp [source,pull]
  | succ j => simp [source,pull,Fin.le_def]

private theorem pull_target (a z : E → V) (i : E) (j : Fin (D i + 1)) :
    pull a z D c (target z D ⟨i,j⟩) = if j < c i then a i else z i := by
  cases j using Fin.lastCases with
  | last => simp [target,pull,not_lt_of_ge (Fin.le_last (c i))]
  | cast j => simp [target,pull,Fin.lt_def]

/-- Follow the prefix towards the initial vertex or the suffix towards the final
vertex. Neither walk crosses the selected step. -/
private theorem tied_fiber (a z : E → V) (D : E → ℕ) (c : (i : E) → Fin (D i + 1)) (v : V) :
    Tied (source a D) (target z D) (pull a z D c ⁻¹' {v}) := by
  intro w constant
  have step (i : E) (j : Fin (D i + 1))
      (left : (if j ≤ c i then a i else z i) = v)
      (right : (if j < c i then a i else z i) = v) :
      w (source a D ⟨i,j⟩) = w (target z D ⟨i,j⟩) :=
    constant ⟨i,j⟩ ((pull_source (c := c) a z i j).trans left)
      ((pull_target (c := c) a z i j).trans right)
  have prefix_eq (i : E) (hi : a i = v) (j : Fin (D i + 1)) (le : j ≤ c i) :
      w (source a D ⟨i,j⟩) = w (.inl v) := by
    induction j using Fin.induction with
    | zero => simp [source,hi]
    | succ j ih =>
      have lt : j.castSucc < c i := le
      have eq := step i j.castSucc ((ite_eq_left lt.le).trans hi) ((ite_eq_left lt).trans hi)
      simpa only [source,target,Fin.cases_succ,Fin.lastCases_castSucc] using
        eq.symm.trans (ih lt.le)
  have suffix_eq (i : E) (hi : z i = v) (j : Fin (D i + 1)) (le : c i ≤ j) :
      w (target z D ⟨i,j⟩) = w (.inl v) := by
    induction j using Fin.reverseInduction
    · simp [target,hi]
    · rename_i j ih
      have lt : c i < j.succ := Nat.succ_le_succ le
      have eq := step i j.succ ((ite_eq_right lt.not_ge).trans hi)
        ((ite_eq_right lt.le.not_gt).trans hi)
      simpa only [source,target,Fin.cases_succ,Fin.lastCases_castSucc] using
        eq.trans (ih lt.le)
  have base (u : Nodes V D) (hu : pull a z D c u = v) : w u = w (.inl v) := by
    rcases u with u | ⟨i,j⟩
    · exact congrArg (fun x ↦ w (.inl x)) hu
    change (if j.val < (c i).val then a i else z i) = v at hu
    split at hu
    · rename_i lt
      simpa only [source,Fin.cases_succ] using prefix_eq i hu j.succ lt
    · rename_i ge
      simpa only [target,Fin.lastCases_castSucc] using suffix_eq i hu j.castSucc (le_of_not_gt ge)
  exact fun u hu t ht ↦ (base u hu).trans (base t ht).symm

theorem pullCollapse : Pull := by
  intro V E a z D c
  refine ⟨fun v ↦ ⟨.inl v,rfl⟩,tied_fiber a z D c,?_⟩
  intro i
  refine ⟨⟨i,c i⟩,.inl ⟨?_,?_⟩⟩
  · exact (pull_source (c := c) a z i (c i)).trans (ite_eq_left le_rfl)
  · exact (pull_target (c := c) a z i (c i)).trans (ite_eq_right (lt_irrefl _))

end GroupOptimization.GeneralDeltaIP.Tracks
