import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Begin
import OAI.Optimization.LinearProgramming.Optimization

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {c : Vec ℤ n}
  {x : Vec ℚ n}

open LP

structure Input where
  p : ℕ
  n : ℕ
  B : ℕ
  A : Mat ℤ p n
  b : Fractions p
  c : Fractions n

namespace Input

def size (I : Input) := I.p + I.n + I.B
def src (I : Input) := lpInput I.A I.b I.c I.B

theorem words : Time size (fun u ↦ u.src.words) := by
  have hp : Time size p := Small.base.mono fun u ↦ by unfold size;omega
  have hn : Time size n := Small.base.mono fun u ↦ by unfold size;omega
  have hb : Time size B := Small.base.mono fun u ↦ by unfold size;omega
  have v := (hp.add hp).add (.const 1)
  have w := (hn.add hn).add (.const 1)
  have mat := ((hp.mul w).add hp).add (.const 1)
  have pair := fun {x y : Input → ℕ} (a : Time size x) (b : Time size y) ↦
    (a.add b).add (.const 1)
  refine (pair (hb.add (.const 1)) (pair mat (pair (pair v v) (pair w w)))).mono fun I ↦ ?_
  simp [src,lpInput,Value.fractions,Value.integerVector,Value.integerMatrix,Value.words,
    Value.rats]

def env : Env Input := make size src words

theorem program {solve : LPSolver} (prog : LPProgram.{0} solve) :
    SP env (fun I ↦ result solve I.A I.b I.c) := by
  have h : SP env src := Run.arg _
  exact resultProgram prog h.snd.fst h.snd.snd.fst h.snd.snd.snd

theorem empty {solve : LPSolver} (ok : LPCorrect solve) (I : Input) (hp : I.p = 0)
    (hn : I.n = 0) :
    result solve I.A I.b I.c = package true true (.pair (.fractions I.c) (.fractions I.b)) := by
  rcases I with ⟨p,n,B,A,b,c⟩
  dsimp only at hp hn ⊢
  subst p n
  have uniq (x y : Fractions 0) : x = y := by
    cases x;cases y;congr 1 <;> exact Subsingleton.elim _ _
  rcases correct ok A b c with ⟨_,_,_,_,lt⟩|⟨_,_,_,_,_,lt⟩|⟨x,y,e,_⟩
  · simp [dotProduct] at lt
  · simp [dotProduct] at lt
  rw [e,uniq x c,uniq y b]
  rfl

theorem assembled {solve : LPSolver} (ok : LPCorrect solve) (prog : LPProgram.{0} solve) :
    Act env (fun I ↦ result solve I.A I.b I.c) := by
  have h : Act env src := Act.arg env rfl
  apply h.snd.snd.fst.fst.len.byZero
  · let E := env.on fun I ↦ I.p = 0
    have arg : Act E (fun I ↦ I.val.src) := Act.arg E rfl
    apply arg.snd.snd.snd.fst.len.byZero
    · let F := E.on fun I ↦ I.val.n = 0
      have ha : Act F (fun I ↦ I.val.val.src) := Act.arg F rfl
      have eq (I : {I : {I : Input // I.p = 0} // I.val.n = 0}) :=
        empty ok I.val.val I.val.property I.property
      simp only [eq]
      have t := ha.fst.bool true
      exact (t.pair t).pair (ha.snd.snd.snd.pair ha.snd.snd.fst)
    let F := E.on fun I ↦ ¬ I.val.n = 0
    have ha : Act F (fun I ↦ I.val.val.src) := Act.arg F rfl
    exact Act.begin (E := F) (fun _ ↦ rfl) ha ha.snd.snd.snd
      (fun I ↦ Nat.pos_of_ne_zero I.property)
      ((program prog).pull ((E.on_lift (fun I ↦ ¬ I.val.n = 0)).trans (env.on_lift _)))
  let E := env.on fun I ↦ ¬ I.p = 0
  have arg : Act E (fun I ↦ I.val.src) := Act.arg E rfl
  exact Act.begin (E := E) (fun _ ↦ rfl) arg arg.snd.snd.fst
    (fun I ↦ Nat.pos_of_ne_zero I.property) ((program prog).pull (env.on_lift _))

theorem solve :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Input,
      Runs q d e I.size I.src (LPReply I.A I.b.val I.c.val) := by
  obtain ⟨solver,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  exact (assembled ok prog).finish (accept := fun I ↦ LPReply I.A I.b.val I.c.val)
    fun I ↦ correct ok I.A I.b I.c

end Input

end GroupOptimization.GroupConstrainedIP.Certificates
