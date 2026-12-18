import GroupOptimization.Minimization.Reduction
import GroupOptimization.Minimization.SolverProgram

/-!
# Congruence-constrained submodular minimization

Variant of Theorem 1.1 with literal expressions. A uniform program handles every order
and every table of a finite abelian group, simultaneously for all target labels.
-/

namespace GroupOptimization.GroupSFM

open Machine

universe w

/-- The exact output map, with the Schrijver tie rule fixed at every pin. -/
noncomputable def Problem.solution (I : Problem) : I.G → Reply (Fin I.n) ℚ :=
  I.result Schrijver.solve

theorem Problem.solution_correct (I : Problem) (r : I.G) :
    OptimalReply (fiber I.d.family I.g r) I.f (I.solution r) :=
  I.result_correct Schrijver.correct r

theorem Problem.solution_program :
    SP env (fun I : Problem.{w} ↦ I.output I.solution) :=
  program Schrijver.program

end GroupOptimization.GroupSFM
