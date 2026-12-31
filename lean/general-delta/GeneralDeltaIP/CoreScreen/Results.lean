import GeneralDeltaIP.CoreScreen.Simple

/-! # Filtering exceptional rows and orienting their complement -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Reading.Core

open GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}

private theorem cleanCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (clean (A i))) := by
  refine data.len.vec fun _ l e ↦ ?_
  have a := (data.pull l).get (i := fun i ↦ i.2) e
  have keep := simpleCode a
  refine (size.pull l).vector fun D r j ↦ ?_
  refine ((keep.pull r).ite ((a.pull r).entry j) (Run.zeroQ D)).congr fun i ↦ ?_
  simp only [clean,Matrix.of_apply]
  split <;> simp

private theorem orientCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (orient (A i))) := by
  refine data.len.vec fun _ l e ↦ ?_
  have a := (data.pull l).get (i := fun i ↦ i.2) e
  refine (size.pull l).vector fun D r j ↦ ?_
  have v := a.pull r
  have first := v.len.all (R := fun i k ↦ A i.1.1 i.1.2 k ≠ 0 → i.2 ≤ k) ?_
  · have zero := ((v.entry j).eqQ (Run.zeroQ D)).iff fun _ ↦ Int.cast_eq_zero
    have sign := first.ite (Run.oneQ D) (Run.oneQ D).negQ
    refine (zero.ite (Run.zeroQ D) sign).congr fun i ↦ ?_
    simp only [orient,Matrix.of_apply]
    split_ifs <;> simp
  intro F p k
  have nz := (((v.pull p).entry k).eqQ (Run.zeroQ F)).neg
  exact (nz.imp ((j.pull p).le k)).iff fun _ ↦ by simp

/-- Keep the cleaned coefficients and the orientation on the same row labels. -/
theorem screenCode (size : SP E (fun i ↦ .idx (n i)))
    (data : SP E (fun i ↦ .integerMatrix (A i))) :
    SP E (fun i ↦ .integerMatrix (clean (A i))) ∧
      SP E (fun i ↦ .integerMatrix (orient (clean (A i)))) := by
  have filtered := cleanCode size data
  exact ⟨filtered, orientCode size filtered⟩

end GroupOptimization.GeneralDeltaIP.Gain.Reading.Core
