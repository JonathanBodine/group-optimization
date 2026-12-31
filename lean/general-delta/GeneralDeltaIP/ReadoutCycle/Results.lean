import GeneralDeltaChallenges.ReadoutSeven

/-! # Extracting seven readings from the four-cycle -/

namespace GroupOptimization.GeneralDeltaIP.Readout

open Relations

theorem cycleExtract : Cycle := by
  let edge : Fin 4 → CycleLabel := fun i ↦ .inr (.inl i)
  let attach : Fin 4 → CycleLabel := fun i ↦ .inr (.inr i)
  let pins : Set CycleLabel := {edge 3,attach 1,attach 2}
  let labels : Fin 7 → CycleLabel :=
    ![.inl 0,.inl 1,attach 3,edge 1,edge 0,edge 2,attach 0]
  have read (m : Bits (Fin 2)) (x : Bits (Fin 4)) (first : x 0 = x 3)
      (left : x 1 = m 1) (right : x 2 = m 0) :
      cycle (m,x) ∘ labels = seven ![m 0,m 1,x 3] := by
    funext i
    fin_cases i <;> simp [cycle,labels,edge,attach,seven,first,left,right] <;> ac_rfl
  refine ⟨pins,labels,?_,?_⟩
  · rintro ⟨m,x⟩ zero
    have eq : ∀ a b : ZMod 2, a + b = 0 → a = b := by decide
    have first : x 3 = x 0 := eq _ _ (zero (edge 3) (by simp [pins]))
    have left : x 1 = m 1 := eq _ _ (zero (attach 1) (by simp [pins]))
    have right : x 2 = m 0 := eq _ _ (zero (attach 2) (by simp [pins]))
    exact ⟨_,read m x first.symm left right⟩
  · intro y
    let m := ![y 0,y 1]
    let x := ![y 2,y 1,y 0,y 2]
    refine ⟨(m,x),?_,?_⟩
    · simp [zeroAt,pins,edge,attach,cycle,m,x,show ∀ a : ZMod 2, a+a = 0 by decide]
    · rw [read m x rfl rfl rfl]
      congr 1
      funext i
      fin_cases i <;> rfl

end GroupOptimization.GeneralDeltaIP.Readout
