import GeneralDeltaIP.Fractional.Program

/-! # Compile rational minimization using one call to a rational maximizer -/

namespace GroupOptimization.GeneralDeltaIP

open IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program

/-- Both preprocessing steps and the subroutine are charged to the
original input size. No oracle or additional parameter is supplied. -/
theorem RationalAt.fractional {Δ : ℕ} (solve : RationalAt Δ) : FractionalAt Δ := by
  let Ω := {I : Fractional.Instance // RankMinors I.A Δ}
  let I : Ω → Fractional.Instance := Subtype.val
  let N := fun i ↦ (I i).m + (I i).n
  let src := fun i ↦ (I i).input
  have words : Time N (fun i ↦ (src i).words) := Fractional.inputWords.pull I
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  have request := Fractional.reduceAct (I := I) arg
  have dim : Time E.N N := Small.base
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,hout,ok⟩ := subroutine request dim fun i ↦ run (I i).reduce i.property
  have valid (i) : ∃ a, out i = Value.ipAnswer a ∧ (I i).Correct a := by
    obtain ⟨a,he,ha⟩ := ok i
    exact ⟨a,he,((I i).correct_iff a).mp ha⟩
  obtain ⟨p,d',e',hp⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := fun i y ↦ ∃ a, y = Value.ipAnswer a ∧ (I i).Correct a) hout valid
  exact ⟨p,d',e',fun J hJ ↦ hp ⟨J,hJ⟩⟩

theorem FractionalAt.mono {Δ D : ℕ} (solve : FractionalAt D) (h : Δ ≤ D) :
    FractionalAt Δ := by
  obtain ⟨q,d,e,run⟩ := solve
  exact ⟨q,d,e,fun I hp ↦ run I (fun r hr rows cols ↦ (hp r hr rows cols).trans h)⟩

end GroupOptimization.GeneralDeltaIP
