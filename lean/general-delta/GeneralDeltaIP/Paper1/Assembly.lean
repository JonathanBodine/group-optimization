import GeneralDeltaIP.Paper1.Budget

/-! # Uniform strongly polynomial assembly of the labeled solver and its slice reports -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open Certificates TrimodularIP.Program TrimodularIP.Margin

namespace Box

variable {D g R L Z M : ℕ} {Ω : Type} {E : Env Ω} {I : Ω → Box}

def ProcedureAt (D g R L Z M : ℕ) :=
  ∃ (q : ICode) (d e : ℕ), ∀ n (S : Source n), S.Valid D g (Normalize.constant D g) →
    Runs q d e (Gain.cost S.input) S.input (S.report R L Z M)

theorem certify (alg : ProcedureAt D g R L Z M)
    {x c : ∀ i, Vec ℤ (I i).N} (hp : ∀ i, (I i).Promised D g)
    (ok : ∀ i, (I i).Feasible (x i))
    (arg : Act E fun i ↦ (I i).input) (h : Act E fun i ↦ .integerVector (x i))
    (w : Act E fun i ↦ .integerVector (c i)) :
    Computes E fun i ↦ (I i).certificate D g R L Z M (x i) (c i) := by
  obtain ⟨b,hb⟩ := Normalize.basis hp arg
  let a : ∀ i, Normalize.Window (I i) D g := fun i ↦ ⟨x i,c i,b i,ok i⟩
  have u := Normalize.Window.act (a := a) arg h w hb
  have size := Normalize.Window.time a hp (indexBound h.len) u.snd
  obtain ⟨q,d,e,run⟩ := alg
  obtain ⟨out,code,valid⟩ := subroutine u.snd size fun i ↦ run _ _ ((a i).valid_source (hp i))
  exact ⟨_,u.fst.pair (u.snd.pair code),fun i ↦ ⟨_,_,_,rfl,(a i).localized,rfl,valid i⟩⟩

def ray {n : ℕ} : Answer n → Bool
  | .unbounded .. => true
  | _ => false

def info {n : ℕ} : Answer n → Value
  | .infeasible => .bit false
  | .optimal x => .integerVector x
  | .unbounded x d => .pair (.integerVector x) (.integerVector d)

theorem positive (alg : ProcedureAt D g R L Z M) (h : ∀ i, (I i).Promised D g)
    (arg : Act E fun i ↦ (I i).input) {a : ∀ i, Answer (I i).N}
    (ans : Act E fun i ↦ .ipAnswer (a i)) (ok : ∀ i, (I i).Correct (a i))
    (pos : ∀ i, a i ≠ .infeasible) :
    Computes E fun i ↦ (I i).combined D g R L Z M := by
  have tag : Act E (fun i ↦ .pair (.bit true) (.pair (.bit (ray (a i))) (info (a i)))) :=
    actCongr ans fun i ↦ by cases e : a i <;> first | rfl | exact (pos i e).elim
  let C := fun i ↦ ray (a i) = true
  have test : Act E (fun i ↦ .bit (decide (C i))) :=
    actCongr tag.snd.fst fun i ↦ by simp [C]
  refine branchAct test ?_ ?_
  · have ex (i : {i // C i}) : ∃ y d, a i.val = .unbounded y d := by
      have p := i.2
      unfold C at p
      cases e : a i.val <;> simp_all [ray]
    choose y d he using ex
    have body : Act (E.on C) (fun i ↦ .pair (.integerVector (y i)) (.integerVector (d i))) :=
      actCongr (actOn tag.snd.snd C) fun i ↦ by rw [he]; rfl
    have seed := actOn arg C
    have w := seed.snd.snd.snd.snd.snd.snd
    have hx (i : {i // C i}) : (I i.val).Feasible (y i) := by
      have f := ok i.val
      rw [he] at f
      exact f.1
    obtain ⟨_,code,valid⟩ := certify (E := E.on C) (I := fun i ↦ I i.1) (x := y) (c := fun i ↦ (I i.1).c)
      alg (fun i ↦ h i.1) hx seed body.fst w
    refine ⟨_,(actOn ans C).pair code, fun i ↦ ⟨a i.1,_,rfl,ok i.1,?_⟩⟩
    rw [he]
    exact valid i
  let F := fun i ↦ ¬ C i
  have ex (i : {i // F i}) : ∃ y, a i.val = .optimal y := by
    have p := i.2
    unfold F C at p
    have hp := pos i.val
    cases e : a i.val <;> simp_all [ray]
  choose y he using ex
  have body : Act (E.on F) (fun i ↦ .integerVector (y i)) :=
    actCongr (actOn tag.snd.snd F) fun i ↦ by rw [he]; rfl
  have hx (i : {i // F i}) : (I i.val).Feasible (y i) := by
    have f := ok i.val
    rw [he] at f
    exact f.1
  have t := actOn arg F
  obtain ⟨_,code,valid⟩ := certify (E := E.on F) (I := fun i ↦ I i.1) (x := y) (c := fun i ↦ (I i.1).c)
    alg (fun i ↦ h i.1) hx t body t.snd.snd.snd.snd.snd.snd
  refine ⟨_,(actOn ans F).pair code, fun i ↦ ⟨a i.1,_,rfl,ok i.1,?_⟩⟩
  rw [he]
  exact valid i

theorem combine (alg : ProcedureAt D g R L Z M) (opt : BoxSolverAt D g)
    (h : ∀ i, (I i).Promised D g) (arg : Act E fun i ↦ (I i).input) :
    Computes E fun i ↦ (I i).combined D g R L Z M := by
  obtain ⟨q,d,e,run⟩ := opt
  obtain ⟨out,code,valid⟩ := subroutine arg (indexBound arg.snd.snd.fst.len)
    (P := fun i v ↦ ∃ a, v = .ipAnswer a ∧ (I i).Correct a) fun i ↦ run _ (h i)
  choose a he ok using valid
  have ans := actCongr code he
  let C := fun i ↦ a i ≠ .infeasible
  have test : Act E (fun i ↦ .bit (decide (C i))) := by
    have tag : Act E (fun i ↦ .pair (.bit (decide (C i)))
        (if C i then .pair (.bit (ray (a i))) (info (a i)) else .bit false)) :=
      actCongr ans fun i ↦ by unfold C; cases a i <;> simp [Value.ipAnswer,ray,info]
    exact tag.fst
  refine branchAct test (positive (E := E.on C) (I := fun i ↦ I i.1) (a := fun i ↦ a i.1) alg
    (fun i ↦ h i.1) (actOn arg C) (actOn ans C) (fun i ↦ ok i.1) (fun i ↦ i.2)) ?_
  have no := actOn (Act.bool arg.fst.fst false) (fun i ↦ ¬ C i)
  refine ⟨_,(actOn ans (fun i ↦ ¬ C i)).pair (no.pair no),
    fun i ↦ ⟨a i.val,_,rfl,ok i.1,?_⟩⟩
  have e : a i.1 = .infeasible := not_not.mp i.2
  rw [e]; rfl

theorem assembly (alg : ProcedureAt D g R L Z M) (opt : BoxSolverAt D g) :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Box, I.Promised D g →
      Runs q d e I.N I.input (I.combined D g R L Z M) := by
  by_contra bad
  let T := ICode × ℕ × ℕ
  have fail (t : T) : ∃ I : Box, I.Promised D g ∧
      ¬ Runs t.1 t.2.1 t.2.2 I.N I.input (I.combined D g R L Z M) := by
    by_contra no
    exact bad ⟨t.1,t.2.1,t.2.2,fun I h ↦ not_not.mp fun e ↦ no ⟨I,h,e⟩⟩
  choose I hp hn using fail
  let N := fun i ↦ (I i).N
  let src := fun i ↦ (I i).input
  have len : Time N (fun i ↦ (src i).words) := words (I := I) Small.base hp
  let E := make N src len
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,code,valid⟩ := combine alg opt hp arg
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := len)
    (accept := fun i ↦ (I i).combined D g R L Z M) code valid
  exact hn (q,d,e) (run (q,d,e))

end Box

/-- Theorem 1.5 with the complete price transcript on each retained branch. -/
theorem boxAndPricing : BoxAndPricing := by
  refine ⟨boxSolver,Slice.leastModulus,?_⟩
  intro D hD
  obtain ⟨R,L,Z,prog⟩ := Source.program D hD
  refine ⟨R,L,Z,fun g hg ↦ ?_⟩
  obtain ⟨M,code⟩ := prog g (Normalize.constant D g) hg
  exact ⟨M,Box.assembly code (boxSolver D g hD hg)⟩

end GroupOptimization.GeneralDeltaIP.Paper.S1
