import GeneralDeltaChallenges.Replay
import GeneralDeltaIP.Contract.Objective
import GeneralDeltaIP.Program.Basic

/-! # A fixed-size infeasibility certificate with a bounded replay checker

The source uses a transcript of a deterministic algorithm. Since the whole
program is available to the checker, rerunning it on the original data also
suffices. The certificate here is exactly the infeasible output of Paper II.
-/

namespace GroupOptimization.GeneralDeltaIP

open IP Matrix Polyhedra GroupConstrainedIP GroupConstrainedIP.Certificates
open GroupSFM GroupSFM.Machine

namespace Replay

def tag {n : ℕ} : Answer n → Bool
  | .infeasible => false
  | _ => true

private def payload {n : ℕ} : Answer n → Value
  | .infeasible => .bit false
  | .optimal x => .pair (.bit false) (.integerVector x)
  | .unbounded x d => .pair (.bit true) (.pair (.integerVector x) (.integerVector d))

private theorem answer_eq {n : ℕ} (a : Answer n) :
    Value.ipAnswer a = .pair (.bit (tag a)) (payload a) := by
  cases a <;> rfl

theorem certificate_eq (n : ℕ) :
    certificate (false,false) = Value.ipAnswer (Answer.infeasible (n := n)) := rfl

theorem accepted_iff (b : Bool × Bool) {I : Instance} {a : Answer I.n} (h : I.Correct a) :
    (!(tag a || (b.1 || b.2))) = true ↔
      b = (false,false) ∧ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b := by
  have hf : tag a = false ↔ ∀ x : Vec ℤ I.n, ¬ I.A *ᵥ x ≤ I.b := by
    rw [show (tag a = false) ↔ a = .infeasible from by cases a <;> simp [tag],
      h.infeasible_iff,not_exists]
  rcases b with ⟨_|_,_|_⟩ <;> simp [hf]

variable {Ω : Type} {N : Ω → ℕ} {P : Ω → ℕ → Prop} {q : ICode} {I : Ω → Instance}
  {b : Ω → Bool × Bool} {a : ∀ i, Answer (I i).n}

private theorem run_or {p : ICode} {src : Ω → Value} {x y : Ω → Bool}
    (h : Seed.Integral.Runs N P src p (fun i ↦ .pair (.bit (x i)) (.bit (y i)))) :
    Seed.Integral.Runs N P src (p.comp (.rational (.prim .or))) (fun i ↦ .bit (x i || y i)) :=
  h.comp (h.out.prim .or .or (fun _ ↦ rfl) (fun _ ↦ rfl))

private theorem run_replay
    (fit : Seed.Integral.Fits N P (fun i ↦ .pair (I i).input (certificate (b i))))
    (run : Seed.Integral.Runs N P (fun i ↦ (I i).input) q (fun i ↦ .ipAnswer (a i))) :
    Seed.Integral.Runs N P (fun i ↦ .pair (I i).input (certificate (b i))) (replayCode q)
      (fun i ↦ .bit (!(tag (a i) || ((b i).1 || (b i).2)))) := by
  simp only [answer_eq] at run
  have r := fit.first.comp run
  have z := run_or ((r.comp r.out.first).pair (run_or fit.second))
  exact z.comp (z.out.prim .not .not (fun _ ↦ rfl) (fun _ ↦ rfl))

end Replay

/-- The checker runs the chosen program once. Its complexity includes all
operations on the original data and both certificate bits. -/
theorem SolvableAt.replayable {Δ : ℕ} (h : SolvableAt Δ) : ReplayableAt Δ := by
  obtain ⟨q,d,e,solve⟩ := h
  let Ω := {I : Instance // I.Promised Δ} × (Bool × Bool)
  let I := fun i : Ω ↦ i.1.val
  let N := fun i : Ω ↦ (I i).m + (I i).n
  let src := fun i : Ω ↦ Value.pair (I i).input (certificate i.2)
  let P := fun (i : Ω) (B : ℕ) ↦ (src i).width ≤ B
  have fit : Seed.Integral.Fits N P src :=
    ⟨((Program.inputWords.pull I).add (.const 3)).add (.const 1),
      Small.budget (fun _ _ h ↦ h)⟩
  choose t out exec _ ht hb a enc ok using fun i : Ω ↦ solve (I i) i.1.property
  have run : Seed.Integral.Runs N P (fun i ↦ (I i).input) q (fun i ↦ .ipAnswer (a i)) := by
    refine ⟨t,fun i ↦ Eq.mp (congrArg (IExec q (I i).input (t i)) (enc i)) (exec i),?_,?_⟩
    · exact ((Small.base.add (.const 2)).pow d).mono fun i ↦ by simpa using ht i
    exact (((Small.base.add fit.first.out.2).add (.const 2)).pow e).mono
      fun i ↦ by simpa using hb i
  obtain ⟨s,check,st,e',sb⟩ := Replay.run_replay (I := I) (b := Prod.snd) (a := a) fit run
  obtain ⟨d',sd⟩ := st.bound
  refine ⟨q,d,e,d',e',fun J hJ ↦ ⟨solve J hJ,fun b ↦ ?_⟩⟩
  let i : Ω := (⟨J,hJ⟩,b)
  refine ⟨s i,_,check i,(Seed.Integral.noCalls (check i)).1,?_,?_,
    _,rfl,Replay.accepted_iff b (ok i)⟩
  · rw [one_mul]
    exact sd i
  rw [one_mul]
  exact sb i _ le_rfl

/-- Adding the replay obligation does not change the solvability claim. -/
theorem replayableAt_iff {Δ : ℕ} : ReplayableAt Δ ↔ SolvableAt Δ := by
  refine ⟨?_,SolvableAt.replayable⟩
  rintro ⟨q,d,e,_,_,h⟩
  exact ⟨q,d,e,fun I hi ↦ (h I hi).1⟩

end GroupOptimization.GeneralDeltaIP
