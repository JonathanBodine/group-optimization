import GeneralDeltaChallenges.ActualProgram
import GeneralDeltaIP.Program.IntegralInput

/-! # Initializing from a nonempty independent family of equations -/

namespace GroupOptimization.GeneralDeltaIP.Actual

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates
open scoped Classical

private theorem entry {N r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ)
    (full : LinearIndependent ℚ (overQ H).row) (j : Fin r) :
    ∃ e, H j e ≠ 0 := by
  by_contra! zero
  exact full.ne_zero j (by ext e; simp [overQ,zero])

theorem vertexPositive {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a : Fin N → Fin m)
    (full : LinearIndependent ℚ (overQ H).row) (pos : 0 < r) : Nonempty (Fin m) := by
  obtain ⟨e,_⟩ := entry H full ⟨0,pos⟩
  exact ⟨a e⟩

theorem eqSeed {Ω : Type} {E : Env Ω} {N r : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ}
    (data : Act E (fun i ↦ .integerMatrix (H i)))
    (full : ∀ i, LinearIndependent ℚ (overQ (H i)).row)
    (pos : ∀ i, 0 < r i) : Act E (fun _ ↦ Seed.seed true) := by
  refine TrimodularIP.UnitBox.Recovery.discrete data data pos ?_
  intro D ha
  let j := fun i ↦ (⟨0,pos i⟩ : Fin (r i))
  have ex := fun i ↦ entry (H i) (full i) (j i)
  have row := ha.get (i := j) (Seed.Run.zero D)
  have hi := row.len.selectIndex (R := fun i e ↦ H i (j i) e ≠ 0) ex (by
    intro F t ht
    have val := (row.pull t).get (i := fun u ↦ u.2) ht
    exact (val.eqQ (val.subQ val)).neg.iff fun _ ↦ by simp)
  have v := row.get (i := fun i ↦ Machine.pick (ex i)) hi
  have ne (i) : (H i (j i) (Machine.pick (ex i)) : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (Machine.pick_spec (ex i))
  exact (Seed.Run.one D).both ((v.divQ v ne).congr fun i ↦ by simp [div_self (ne i)])

end GroupOptimization.GeneralDeltaIP.Actual
