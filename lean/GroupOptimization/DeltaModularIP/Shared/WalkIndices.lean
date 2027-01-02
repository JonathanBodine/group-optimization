import GroupOptimization.EP.GainGraph

/-! # Indexing consecutive edges of a walk -/

namespace GroupOptimization.DeltaModularIP.WalkIndices

open GainGraphs

variable {V E G : Type}

/-- At a position of a walk, the adjacent endpoints agree. At the first
and last positions the prescribed endpoints are recovered. -/
theorem endpoints {D : GainMultidigraph V E G}
    {x y : V} {L : List E} (hf : Follows D x L y) (i : Fin L.length) :
    (i.val = 0 → D.tail (L.get i) = x) ∧
    (∀ j : Fin L.length, i.val + 1 = j.val → D.head (L.get i) = D.tail (L.get j)) ∧
    (i.val + 1 = L.length → D.head (L.get i) = y) := by
  induction L generalizing x with
  | nil => exact Fin.elim0 i
  | cons e L ih =>
    obtain ⟨rfl,hf⟩ := hf
    cases i using Fin.cases with
    | zero =>
      refine ⟨fun _ ↦ rfl, ?_, ?_⟩
      · intro j hj
        cases j using Fin.cases with
        | zero => simp at hj
        | succ j => exact ((ih hf j).1 (by simpa using hj.symm)).symm
      · cases L with
        | nil => exact fun _ ↦ hf
        | cons => simp
    | succ i =>
      refine ⟨by simp, ?_, fun h ↦ (ih hf i).2.2 (by simpa using h)⟩
      intro j hj
      cases j using Fin.cases with
      | zero => simp at hj
      | succ j => exact (ih hf i).2.1 j (by simpa using hj)

/-- Distinct entries in the image list distinguish the original positions. -/
theorem injective {A B : Type} {L : List A} (f : A → B)
    (h : (L.map f).Nodup) : Function.Injective (fun i ↦ f (L.get i)) := by
  intro i j he
  have inj := List.nodup_iff_injective_get.mp h
  have eq : (L.map f).get ⟨i.val,by simp⟩ = (L.map f).get ⟨j.val,by simp⟩ := by
    simpa [List.get_eq_getElem] using he
  exact Fin.ext (congrArg (@Fin.val (L.map f).length) (inj eq))

end GroupOptimization.DeltaModularIP.WalkIndices
