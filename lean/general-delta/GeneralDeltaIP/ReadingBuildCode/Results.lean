import GeneralDeltaIP.ReadingBuildCode.Extend

/-! # Iterating the construction with bounded integer registers

The state has a fixed shape throughout the loop. The mask uses
no rational registers, and each entry of the partial left inverse
is zero or a signed unit.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading

open Matrix Finset GroupSFM.Machine

private theorem state_width {N m : ℕ} (a : State m N)
    (small : ∀ j k, |a.R j k| ≤ 1) : a.input.width ≤ 3 := by
  refine max_le ?_ (Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ ?_)
  · exact Finset.sup_le fun _ _ ↦ Nat.zero_le _
  have h := abs_le.mp (small j k)
  have values : a.R j k = -1 ∨ a.R j k = 0 ∨ a.R j k = 1 := by omega
  rcases values with eq | eq | eq <;> rw [eq] <;> decide

theorem buildCode {Ω : Type} {E : Env Ω} {N m : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (N i)) (Fin (m i)) ℤ}
    (size : SP E (fun i ↦ .idx (m i)))
    (matrix : SP E (fun i ↦ .integerMatrix (A i)))
    (small : ∀ i r j k, |(build (A i) r).R j k| ≤ 1) :
    SP E (fun i ↦ .integerMatrix (build (A i) (m i)).R) := by
  let value := fun i r ↦ (build (A i) r).input
  have init : SP E (fun i ↦ value i 0) := by
    refine size.empty.both (Q := fun _ _ ↦ True) ?_
    refine size.vec fun _ l _ ↦ (matrix.len.pull l).vector fun F _ _ ↦ ?_
    exact (Run.zeroQ F).congr fun _ ↦ by simp [build]
  have store : Storage E m value (fun _ _ _ ↦ True) := by
    constructor
    · refine (init.words.pull Sigma.fst).mono fun i ↦ ?_
      simp [value, State.input, Value.mask, Value.integerMatrix, Value.integerVector,
        Value.rats, Value.words]
    exact (GroupSFM.Machine.Small.const 3).mono fun i ↦ state_width _ (small i.1 _)
  have code := size.fold init store ?_
  · exact code.snd
  intro D l _ current
  exact BuildCode.extendCode (E := D) (a := fun i ↦ build (A i.1) i.2.val)
    (matrix.pull l) current

end GroupOptimization.GeneralDeltaIP.Gain.Reading
