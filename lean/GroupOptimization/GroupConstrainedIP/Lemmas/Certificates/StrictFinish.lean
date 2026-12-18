import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictStart
import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.StrictDistance

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits
open scoped Classical
variable {p n m : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

namespace Rows
open StrictIP Data
def answer (s : LPSolver) (I : Data) :=
  if I.n = 0 then nil I else reply s I.A I.b I.c I.L.m

theorem assembled (ok : LPCorrect s) (prog : LPProgram.{1} s) :
    Act env (answer s) := by
  have h : Act env input := Act.arg _ rfl
  apply h.snd.snd.snd.fst.len.byZero
  · obtain ⟨q,t,he,ht,hb⟩ := nilAct
    let f := fun I : {I : Data // I.n = 0} ↦ I.val
    exact ⟨q,t ∘ f,fun I ↦ by simp only [answer,I.2,ite_true];exact he I.val,ht.pull f,hb.pull f⟩
  let D := env.on (fun I ↦ ¬ I.n = 0)
  have arg : Act D (fun I ↦ I.val.input) := Act.arg _ rfl
  apply Act.begin (E := D) (fun _ ↦ rfl) arg arg.snd.snd.snd (fun I ↦ Nat.pos_of_ne_zero I.2)
  have a : SP D (fun I ↦ I.val.input) := Run.arg _
  exact (replyProgram ok prog a.fst.fst.len a.snd.fst a.snd.snd.fst a.snd.snd.snd).congr
    fun I ↦ (ite_eq_right I.2).symm

theorem run :
    ∃ (q : ICode) (d e : ℕ), ∀ I : Data, Runs q d e I.size I.input (solved I.A I.b I.c I.L) := by
  obtain ⟨solver,ok,prog⟩ := lpProgram.{1} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  apply Act.finish (N := size) (src := input) (h := words) (assembled ok prog)
  intro I
  unfold answer
  split
  · exact nilSolved _ (by assumption)
  exact solveMin ok _ _ _ _

end Rows
end GroupOptimization.GroupConstrainedIP.Certificates
