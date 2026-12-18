import GroupOptimization.GroupConstrainedIP.Lemmas.Certificates.Register

namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra GroupSFM.Machine LP OAI.Optimization.LinearProgramming

universe w

variable {Ω : Type w} {E : Env Ω} {m n : Ω → ℕ}

theorem extract_program {s : Ω → RAM.State ℚ}
    (h : SP E (fun u ↦ .lpResult (m u+1) (n u+1) (s u))) :
    SP E (fun u ↦ (extract (m u) (n u) (s u)).encode) := by
  refine h.share fun D _ a _ ↦ ?_
  have test := a.fst.eq (.zero D)
  have y := test.iteRats (a.snd.fst.tailQ) (a.snd.snd.snd.fst.tailQ)
  exact a.fst.both (y.both ((a.snd.snd.fst.tailQ).both
    (a.snd.snd.snd.snd.fst.both (a.snd.snd.snd.snd.snd.tailQ))))

theorem call_program {solve : LPSolver} (h : LPProgram.{w} solve)
    {M : ∀ u, Mat ℚ (m u) (n u)} {b : ∀ u, Vec ℚ (m u)} {c : ∀ u, Vec ℚ (n u)}
    (ha : SP E (fun u ↦ .mat (M u))) (hb : SP E (fun u ↦ .rats (b u)))
    (hc : SP E (fun u ↦ .rats (c u))) :
    SP E (fun u ↦ (call solve (M u) (b u) (c u)).encode) := by
  exact extract_program (m := m) (n := n)
    (h (fun _ ↦ Nat.succ_pos _) (fun _ ↦ Nat.succ_pos _)
      (hb.len.add (.one E)) (hc.len.add (.one E)) (ha.borderQ hc.len) hb.padQ hc.padQ)

end GroupOptimization.GroupConstrainedIP.Certificates

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Certificates

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP
open scoped Classical

universe v
variable {Ω : Type v} {E : Env Ω} {p n m k : Ω → ℕ}
  {A : ∀ u, Mat ℤ (p u) (n u)} {b : ∀ u, Vec ℤ (p u)} {c : ∀ u, Vec ℤ (n u)}
  {x : ∀ u, Vec ℚ (n u)} {solve : LPSolver}

theorem repairProgram (prog : LPProgram.{v} solve) (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .integerVector (b u))) (hc : SP E (fun u ↦ .integerVector (c u)))
    (hx : SP E (fun u ↦ .rats (x u))) (hk : SP E (fun u ↦ .rat (k u))) :
    SP E (fun u ↦ repair solve (A u) (b u) (c u) (x u) (k u)) := by
  have r := extendProgram ha hx
  have t := appendProgram hb (zeroProgram hx.len)
  have cost := perturb_program (A := fun u ↦ extend (A u) (x u)) (c := c) r hc
  have ans := call_program (M := fun u ↦ overQ (extend (A u) (x u)))
    (b := fun u ↦ intVec ℚ (Fin.append (b u) (0 : Vec ℤ (n u)))) prog r t cost
  exact displayProgram r t ans.snd.snd.fst hk

theorem scaleProgram (hc : SP E (fun u ↦ .integerVector (c u)))
    (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ .rats (scaleDown (c u) (x u))) := by
  have h : SP E (fun u ↦ .rat (-(intVec ℚ (c u) ⬝ᵥ x u))) := (hc.dot hx).negQ
  refine (h.eqQ (Run.zeroQ E)).branchOn ?_ ?_
  · intro D l
    exact (hx.pull l).congr fun i ↦ by simp only [scaleDown,i.2,ite_true]
  intro D l
  have t := (Run.oneQ D).divQ (h.pull l) fun i ↦ i.2
  refine (hx.len.pull l).vector fun F r hj ↦ ?_
  exact ((t.pull r).mulQ ((hx.pull (r.trans l)).entry hj)).congr fun i ↦ by
    simp only [scaleDown,i.1.2,ite_false,one_div,Pi.smul_apply,smul_eq_mul]

theorem separateProgram (prog : LPProgram.{v} solve)
    (ha : SP E (fun u ↦ .integerMatrix (A u))) (hc : SP E (fun u ↦ .integerVector (c u)))
    (hx : SP E (fun u ↦ .rats (x u))) :
    SP E (fun u ↦ separate solve (A u) (c u) (x u)) := by
  have row : SP E (fun u ↦ .integerMatrix (Matrix.of fun _ : Fin 1 ↦ c u)) :=
    (Run.one E).vec fun _ l _ ↦ hc.pull l
  have rhs : SP E (fun _ ↦ .integerVector (fun _ : Fin 1 ↦ (-1 : ℤ))) := by
    refine (Run.one E).vector fun D _ _ ↦ ?_
    exact (Run.oneQ D).negQ.congr fun _ ↦ by simp
  exact repairProgram (k := fun _ ↦ 1) prog (stackProgram ha row)
    (appendProgram (zeroProgram ha.len) rhs) (zeroProgram hc.len) (scaleProgram hc hx)
    ((Run.oneQ E).congr fun _ ↦ by simp)

theorem factors {v : ∀ u, Fractions (n u)}
    (h : SP E (fun u ↦ .fractions (v u))) :
    SP E (fun u ↦ .rat (factor (v u))) :=
  h.snd.prodQArray.congr fun u ↦ by simp [factor]

theorem clearProgram {v : ∀ u, Fractions (n u)}
    (h : SP E (fun u ↦ .fractions (v u))) :
    SP E (fun u ↦ .integerVector (clearVec (v u))) := by
  have a := factors h
  have b := h.fractionValues
  have w : SP E (fun u ↦ .rats (((factor (v u)) : ℚ) • (v u).val)) :=
    b.len.vector fun _ l hi ↦ (a.pull l).mulQ ((b.pull l).entry hi)
  exact w.congr fun u ↦ congrArg Value.rats (cleared (v u)).symm

theorem resultProgram (prog : LPProgram.{v} solve)
    {v : ∀ u, Fractions (n u)} {w : ∀ u, Fractions (p u)}
    (ha : SP E (fun u ↦ .integerMatrix (A u)))
    (hb : SP E (fun u ↦ .fractions (w u))) (hc : SP E (fun u ↦ .fractions (v u))) :
    SP E (fun u ↦ result solve (A u) (w u) (v u)) := by
  have b := clearProgram hb
  have c := clearProgram hc
  have r := call_program (M := fun u ↦ overQ (A u)) (b := fun u ↦ intVec ℚ (clearVec (w u)))
    (c := fun u ↦ intVec ℚ (clearVec (v u))) prog ha b c
  have d := dualProgram ha c.len
  have t := appendProgram (zeroProgram b.len) (appendProgram c (negProgram c))
  have no := Run.no E
  have yes := Run.yes E
  have fail := separateProgram prog d b r.snd.fst
  have y := repairProgram prog d t (negProgram b) r.snd.fst (factors hc)
  have x := repairProgram prog ha b c r.snd.snd.fst (factors hb)
  have z := repairProgram prog ha b (zeroProgram c.len) r.snd.snd.fst (factors hb)
  have ray := separateProgram prog ha (negProgram c) r.snd.snd.snd.snd
  exact (r.fst.eq (Run.zero E)).ite ((no.both no).both fail)
    ((r.fst.eq (Run.one E)).ite ((yes.both yes).both (x.both y))
      ((yes.both no).both (z.both ray)))

end GroupOptimization.GroupConstrainedIP.Certificates
