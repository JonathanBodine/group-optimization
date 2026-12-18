import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Indexed
noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

namespace Data
variable {indexed : Bool} {a : ℕ}

theorem actual {Ω : Type*} {E : Env Ω} (i : Ω → Data indexed a) (e : E.src = src ∘ i) :
    Act E E.src ∧ Act E (fun u ↦ (i u).I.input) := by
  cases indexed
  · have h : Act E (fun u ↦ (i u).I.input) := Act.arg _ e
    exact ⟨by rw [e];exact h,h⟩
  have h : Act E (fun u ↦ (src ∘ i) u) := Act.arg _ e
  exact ⟨by rw [e];exact h,h.fst⟩

theorem noVars {Ω : Type*} {E : Env Ω} {β : Ω → Bool} {I : ∀ u, Presentation (β u)}
    (a : Act E (fun u ↦ (I u).input)) :
    Act E (fun u ↦ empty (I u)) := by
  obtain ⟨_,tab⟩ := a.snd.fst.fst
  obtain ⟨_,same⟩ := a
  have pad := same.pair (tab.pair same)
  have init := pad.comp (Seed.Integral.start (fun u ↦ ((I u).L.e.symm 0).pos) pad.out)
  have first := init.comp init.out.first
  have unit : Act E (fun _ ↦ .idx 1) := ⟨_,first.comp first.out.first⟩
  have c := (show Act E (fun u ↦ (I u).input) from ⟨_,same⟩).snd.snd.snd.snd.fst
  exact (unit.pair c).pair (c.fst.pair c.fst)

theorem assembled (ok : LPCorrect s) (prog : LPProgram.{1} s) :
    Act (@env indexed a) (out s) := by
  let E := @env indexed a
  have h := input E rfl
  apply h.snd.snd.snd.snd.fst.fst.len.byZero
  · let i := fun u : {u : Data indexed a // u.I.n = 0} ↦ u.val
    let F := E.on fun i ↦ i.I.n = 0
    have f := (actual (E := F) i rfl).2
    have e (u : {u : Data indexed a // u.I.n = 0}) : out s u.val = empty u.val.I :=
      ite_eq_left u.2
    simp only [e];exact noVars (I := fun u ↦ (i u).I) f
  let i := fun u : {u : Data indexed a // ¬ u.I.n = 0} ↦ u.val
  let F := E.on fun i ↦ ¬ i.I.n = 0
  have e (u : {u : Data indexed a // ¬ u.I.n = 0}) :
      out s u.val = answer u.val.I u.val.D (plan s u.val.I) := ite_eq_right u.2
  simp only [e]
  have ⟨f,g⟩ := actual (E := F) i rfl
  have ⟨b,d⟩ := parameters (E := F) i rfl
  exact Act.beginInteger f g.snd.snd.snd.snd.fst (fun u ↦ Nat.pos_of_ne_zero u.2)
    (active (I := fun u ↦ (i u).I) ok prog (fun _ ↦ rfl) b d)

theorem run (indexed : Bool) (a : ℕ) :
    ∃ (q : ICode) (d e : ℕ), ∀ i : Data indexed a,
      Runs q d e i.N i.src (Preprocessed i.I i.D) := by
  obtain ⟨solver,ok,prog⟩ := lpProgram.{1} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  apply Act.finish (N := N) (src := src) (h := words) (assembled ok prog)
  exact good ok

end Data
end GroupOptimization.GroupConstrainedIP.Intervals
