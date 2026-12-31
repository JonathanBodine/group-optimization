import GeneralDeltaChallenges.RegularSolver
import GeneralDeltaIP.Program.IntegralInput
import TrimodularIP.Timing.Empty

/-! # From labelled minimization to ordinary maximization

The only labels belong to the one-element group. The machine constructs the
group table, reverses the objective by negating its numerators, and charges
the extra unit in the dimension sum. For zero columns the direct scan of
the right-hand side avoids having to create a numerical unit.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Program

open Matrix IP GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine TrimodularIP.Program TrimodularIP.Lineality

/-- No equations, coordinate bounds or nontrivial group constraints. -/
def labelled (I : TrimodularIP.Instance) : StrictIP.Data :=
  ⟨I.m,I.n,unit I.n,I.A,I.b,reverseCost I.c⟩

/-- The encoding of the answer is unchanged, including the improving ray. -/
theorem labelled_correct (I : TrimodularIP.Instance) (a : Answer I.n) :
    (labelled I).problem.Correct a ↔ I.Correct a := by
  have hf : (labelled I).problem.Feasible = fun x ↦ I.A *ᵥ x ≤ I.b := by
    funext x
    refine propext ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_,?_,?_⟩⟩
    · simp [labelled,StrictIP.Data.problem,Inequalities.plain]
    · simp [labelled,StrictIP.Data.problem,Inequalities.plain,Within]
    · exact @Subsingleton.elim Unit _ _ _
  have hd : (labelled I).problem.Direction = fun d ↦ I.A *ᵥ d ≤ 0 := by
    funext d
    refine propext ⟨fun h ↦ h.1,fun h ↦ ⟨h,?_,?_,?_⟩⟩
    · simp [labelled,StrictIP.Data.problem,Inequalities.plain]
    · simp [labelled,StrictIP.Data.problem,Inequalities.plain,Recedes]
    · exact @Subsingleton.elim Unit _ _ _
  rw [Inequalities.Correct,hf,hd]
  exact correct_reverse I a

variable {Ω : Type} {E : Env Ω} {I : Ω → TrimodularIP.Instance}

/-- Assemble the input of Paper II, equation (1.2), from rational data.
The positive denominator at the first column provides the machine unit. -/
theorem labelled_input (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, 0 < (I i).n) :
    Act E (fun i ↦ (labelled (I i)).input) := by
  have hc := arg.snd.snd
  have u := seedOfFractions (w := fun i ↦ (I i).c) hc hn
  refine (labels u hc.fst.len).pair (arg.fst.pair (arg.snd.fst.pair ?_))
  refine mapAct u hc fun _ h ↦ ?_
  exact (negProgram h.fst).both h.snd

/-- No group program is invoked for the empty objective, so this case works
even when the three input arrays are all empty. -/
theorem empty_max (arg : Act E (fun i ↦ (I i).input)) (hn : ∀ i, (I i).n = 0) :
    Computes E fun i out ↦ ∃ a, out = .ipAnswer a ∧ (I i).Correct a := by
  obtain ⟨out,hout,ok⟩ := TrimodularIP.Short.Translation.emptyAct (I := I) arg hn
  refine ⟨out,hout,fun i ↦ ?_⟩
  obtain ⟨a,enc,valid⟩ := ok i
  refine ⟨a,enc,(correct_reverse _ _).mp ?_⟩
  have he : reverseCost (I i).c = (I i).c := by
    have hnum : -(I i).c.num = (I i).c.num := by
      ext j
      have := j.isLt
      have := hn i
      omega
    simp [reverseCost,hnum]
  rw [he]
  exact valid

/-- Any uniform solver for the labelled requests gives a rational maximizer
on the corresponding promise, without requiring a test for the promise. -/
theorem of_labelled {Q : TrimodularIP.Instance → Prop}
    (solve : ∃ (q : ICode) (d e : ℕ), ∀ J : TrimodularIP.Instance, Q J →
      Solves q d e (labelled J).size (labelled J).input (labelled J).problem.Correct) :
    SolvesRationalOn Q := by
  obtain ⟨q,d,e,run⟩ := solve
  let Ω := {J : TrimodularIP.Instance // Q J}
  let I : Ω → TrimodularIP.Instance := Subtype.val
  let N := fun i ↦ (I i).m + (I i).n
  let src := fun i ↦ (I i).input
  have words : Time N (fun i ↦ (src i).words) := TrimodularIP.Program.inputWords.pull I
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  let valid := fun i out ↦ ∃ a, out = Value.ipAnswer a ∧ (I i).Correct a
  have code : Computes E valid := by
    refine branchAct arg.snd.snd.fst.len.empty ?_ ?_
    · exact empty_max (I := fun i : {i // (I i).n = 0} ↦ I i.val)
        (actOn arg (fun i ↦ (I i).n = 0)) (fun i ↦ i.2)
    have a := actOn arg (fun i ↦ (I i).n ≠ 0)
    have data := labelled_input (I := fun i : {i // (I i).n ≠ 0} ↦ I i.val) a
      (fun i ↦ Nat.pos_of_ne_zero i.2)
    have dim := ((indexBound a.fst.len).add (indexBound a.snd.snd.fst.len)).add (.const 1)
    obtain ⟨out,hout,ok⟩ := subroutine data dim fun i ↦ run (I i.val) i.val.property
    refine ⟨out,hout,fun i ↦ ?_⟩
    obtain ⟨ans,enc,h⟩ := ok i
    exact ⟨ans,enc,(labelled_correct _ _).mp h⟩
  obtain ⟨out,hout,ok⟩ := code
  obtain ⟨p,b,c,h⟩ := Act.finish (N := N) (src := src) (h := words) (accept := valid) hout ok
  exact ⟨p,b,c,fun J hj ↦ h ⟨J,hj⟩⟩

end GroupOptimization.GeneralDeltaIP.Program
