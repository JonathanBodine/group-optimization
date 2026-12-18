import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Limits
import GroupOptimization.GroupConstrainedIP.Lemmas.Intervals.Message

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Intervals
open Polyhedra Matrix IP GroupSFM GroupSFM.Machine LP Circuits Certificates FiniteBox
open scoped Classical
variable {p n m D : ℕ} {A : Mat ℤ p n} {b : Vec ℤ p} {w : Fractions n} {s : LPSolver}

variable {β : Bool}

def plan (s : LPSolver) : {β : Bool} → Presentation β → Value
  | false,I => reply s (system (eqMatrix I.v I.b) I.lower I.upper)
      (rhs (eqTarget I.v I.b) I.lower I.upper) I.c I.L.m
  | true,I => reply s (system (pointMatrix I.v I.b) I.lower I.upper)
      (rhs (pointTarget I.v I.b) I.lower I.upper) I.c I.L.m

theorem certified (ok : LPCorrect s) (I : Presentation β) (hi : Independent I) (hd : μ I.space ≤ D) :
    Preprocessed I D (answer I D (plan s I)) := by
  cases β
  · have eq (x) : region (system (eqMatrix I.v I.b) I.lower I.upper)
        (rhs (eqTarget I.v I.b) I.lower I.upper) x ↔ I.relaxation x := by
      rw [system_iff,← viaRows];rfl
    exact post I eq hd (solveMin ok _ _ _ _)
  have eq (x) : region (system (pointMatrix I.v I.b) I.lower I.upper)
        (rhs (pointTarget I.v I.b) I.lower I.upper) x ↔ I.relaxation x := by
    rw [system_iff,← viaPoint I hi];rfl
  exact post I eq hd (solveMin ok _ _ _ _)

universe v
variable {Ω : Type v} {E : Env Ω} {r k h : Ω → ℕ}
  {M : ∀ i, Mat ℤ (r i) (k i)} {N : ∀ i, Mat ℤ (k i) (h i)}
  {X : ∀ i, Mat ℤ (k i) (k i)} {B : ∀ i, Vec ℤ (r i)}
  {V : ∀ i, Fin (r i) → Fractions (k i)} {W : ∀ i, Fractions (k i)}
  {C : ∀ i, Fractions (r i)} {L U : ∀ i, Vec (Option ℤ) (k i)}

theorem single (ok : LPCorrect s) (prog : LPProgram.{v} s) {I : Ω → Presentation β}
    (a : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ message (I i).c (plan s (I i))) := by
  have m := a.snd.fst.fst.len
  have l := a.snd.snd.fst
  have u := a.snd.snd.snd.fst
  have c := a.snd.snd.snd.snd.fst
  have f := a.snd.snd.snd.snd.snd
  cases β
  · have r := rowCode (C := fun i ↦ (I i).b) (V := fun i ↦ (I i).v) f.fst f.snd
    have g := systemCode r.1 r.2 l u
    exact raw ok prog m g.1 g.2 c
  have r := pointCode (W := fun i ↦ (I i).b) (V := fun i ↦ (I i).v) f.fst f.snd
  have g := systemCode r.1 r.2 l u
  exact raw ok prog m g.1 g.2 c

def switch {α β : Bool} (I : Presentation α) (e : α = β) : Presentation β := e ▸ I
theorem switched {α β : Bool} (I : Presentation α) (e : α = β) :
    I.input = (switch I e).input ∧
    message (switch I e).c (plan s (switch I e)) = message I.c (plan s I) := by subst β;exact ⟨rfl,rfl⟩

theorem both (ok : LPCorrect s) (prog : LPProgram.{v} s)
    {β : Ω → Bool} {I : ∀ i, Presentation (β i)} (a : SP E (fun i ↦ (I i).input)) :
    SP E (fun i ↦ message (I i).c (plan s (I i))) := by
  apply a.fst.holds.branchOn
  · intro D l
    let J := fun i : {i // β i = true} ↦ switch (I i.1) i.2
    exact (single (I := J) ok prog ((a.pull l).congr fun i ↦
      (switched (s := s) (I i.1) i.2).1)).congr fun i ↦ (switched (I i.1) i.2).2
  intro D l
  let J := fun i : {i // ¬ β i = true} ↦ switch (I i.1) (Bool.eq_false_iff.mpr i.2)
  exact (single (I := J) ok prog ((a.pull l).congr fun i ↦
    (switched (s := s) (I i.1) (Bool.eq_false_iff.mpr i.2)).1)).congr fun i ↦
      (switched (I i.1) (Bool.eq_false_iff.mpr i.2)).2

end GroupOptimization.GroupConstrainedIP.Intervals
