import GeneralDeltaChallenges.SignalAtoms

namespace GroupOptimization.GeneralDeltaIP.Signal

open Finset Relations
open scoped Classical

theorem freeRows : Free := by
  intro R C S T _ _ P o D r flag
  let M : Schedule R C D Empty := ⟨Subtype.val, Empty.elim, fun _ ↦ 0, Empty.elim⟩
  have inside (w : Bits D) (i : D) : collect M.row w i.val = w i := by
    unfold collect
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · exact ite_eq_left rfl
    · exact fun j _ ne ↦ ite_eq_right (fun eq ↦ ne (Subtype.ext eq))
  have outside (w : Bits D) (i : R) (hi : i ∉ D) : collect M.row w i = 0 := by
    refine sum_eq_zero fun j _ ↦ ite_eq_right ?_
    intro eq
    exact hi (eq ▸ j.property)
  refine ⟨D, Empty, inferInstance, inferInstance, M, ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, hi⟩ := flag h
    exact ⟨⟨i, hi⟩⟩
  · intro x z a b
    constructor
    · intro fixed
      let w : Bits D := fun i ↦ b i - a i
      refine ⟨w, ?_, fun j ↦ Empty.elim j⟩
      funext i
      rw [Pi.add_apply]
      by_cases hi : i ∈ D
      · rw [inside w ⟨i, hi⟩]
        exact (add_sub_cancel _ _).symm
      · rw [outside w i hi, add_zero]
        exact fixed i hi
    · rintro ⟨w, rfl, _⟩ i hi
      rw [Pi.add_apply, outside w i hi, add_zero]
  · intro x z a b u v left right
    have eq := add_left_cancel (left.1.symm.trans right.1)
    funext i
    rw [← inside u i, eq, inside]

theorem checkCols : Check := by
  intro R C S T _ _ P o D finite
  let _ := finite.fintype
  let M : Schedule R C Empty D := ⟨Empty.elim, Subtype.val, Empty.elim, fun _ ↦ 0⟩
  have zero (w : Bits Empty) : collect M.row w = 0 := by
    funext i
    simp [collect]
  refine ⟨Empty, D, inferInstance, inferInstance, M, by simp, ?_, ?_⟩
  · intro x z a b
    simp only [check, runs, zero, add_zero]
    constructor
    · exact fun h ↦ ⟨0, h.1, fun c ↦ h.2 c c.property⟩
    · exact fun ⟨_, eq, test⟩ ↦ ⟨eq, fun c hc ↦ test ⟨c, hc⟩⟩
  · intro _ _ _ _ _ _ _ _
    exact Subsingleton.elim _ _

end GroupOptimization.GeneralDeltaIP.Signal
