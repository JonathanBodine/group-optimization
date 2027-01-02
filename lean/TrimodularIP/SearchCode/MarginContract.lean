import TrimodularChallenges.Separation
import TrimodularIP.SearchCode.DisplaySeparation

/-! # The explicit projected inequalities of Lemma 3.1 -/

namespace GroupOptimization.TrimodularIP

open Matrix Margin

theorem fixedMarginSeparation : FixedMarginSeparation := by
  intro Ω F box sub h
  let P (i : Ω) : Shadow (F i).k :=
    ⟨(F i).n,(F i).m,Matrix.of fun r j ↦ ((F i).row r).val j.succ,
      fun r ↦ ((F i).row r).val 0,(F i).coord⟩
  let G (i : Ω) : Problem :=
    ⟨(F i).k,P i,(F i).data,(F i).S,(F i).accept,box i,sub i⟩
  have spec : Problem.FractionOracle G := by
    obtain ⟨oracle,d,e,call⟩ := h
    refine ⟨oracle,d,e,fun i u hu ↦ ?_⟩
    obtain ⟨cost,out,exec,calls,time,bits,r⟩ := call i u hu
    refine ⟨cost,out,exec,calls,time,bits,?_⟩
    rcases r with ⟨a,he,ha⟩ | ⟨b,he,hb⟩
    · exact ⟨.inl a,he,ha⟩
    exact ⟨.inr b,he,hb⟩
  obtain ⟨program,d,e,run⟩ := Problem.displaySeparation spec
  exact ⟨program,d,e,fun i ↦ run i ⟨(F i).row,fun _ ↦ rfl,fun _ _ ↦ rfl⟩⟩

end GroupOptimization.TrimodularIP
