import GeneralDeltaIP.DisplayIP.Active
import GeneralDeltaIP.Program.Basic

/-! # Compiling the inequality solver for a short supplied display -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

private structure DisplayInput (P : Encoding) (D : ℕ) where
  I : Instance
  z : Value
  promised : I.Promised D
  valid : P I.m I.kernel z

/-- The display cost is bounded by a fixed polynomial in the original row
count. This bounds its word count and, separately, the extra width available
to the inner pricing call. -/
theorem displayIP : DisplayIP := by
  intro P D a t pos short near solve
  let N := fun R : DisplayInput P D ↦ R.I.m + R.I.n
  let src := fun R : DisplayInput P D ↦ Value.pair R.I.input R.z
  have rows : Time N (fun R ↦ R.I.m) := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have budget : Time N (fun R ↦ cost R.z) :=
    ((rows.add (.const 2)).pow t).mono fun R ↦ short _ _ _ R.valid
  have orig : Time N (fun R ↦ R.I.input.words) := Program.inputWords.pull DisplayInput.I
  have extra : Time N (fun R ↦ R.z.words) := budget.mono fun _ ↦ Nat.le_add_right ..
  have words : Time N (fun R ↦ (src R).words) := (orig.add extra).add (.const 1)
  have small : Time N (fun R ↦ R.z.width) := budget.mono fun _ ↦ Nat.le_add_left ..
  let E := make N src words
  have pair : Act E src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := DisplayIP.execute (I := DisplayInput.I) pos solve pair.fst pair.snd
    small DisplayInput.promised DisplayInput.valid (fun R ↦ near _ _ _ R.valid)
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun R v ↦ ∃ z, v = .ipAnswer z ∧ R.I.Correct z) code ok
  exact ⟨q,d,e,fun I z p g ↦ run ⟨I,z,p,g⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
