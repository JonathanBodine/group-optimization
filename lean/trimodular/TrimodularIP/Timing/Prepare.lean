import TrimodularIP.Timing.BasisAct

/-!
A timed working-vertex calculation from the original matrix and price.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical



/-- The data returned before compression. A feasible instance carries the
rational working vertex, even in the case of an improving integral ray. -/
def Ready (I : TrimodularIP.Instance) (v : Value) : Prop :=
  ∃ (U : Mat ℤ I.n I.n) (out : Value),
    v = .pair (.integerMatrix U) (.pair (.integerMatrix (I.A * U))
      (.pair (.integerVector (transformed U I.c)) out)) ∧
    Normalizes I.A U ∧ Prepared (I.A * U) I.b (transformed U I.c) out

open Program

variable {Ω : Type*} {E : Env Ω} {I : Ω → TrimodularIP.Instance}

/-- A single strongly polynomial computation starting from the input of
Theorem 1.1. No basis or table for a group is part of the input. -/
theorem inputAct (u : Act E (fun _ ↦ Seed.seed true))
    (x : Act E (fun i ↦ (I i).input))
    (hr : ∀ i, (overQ (I i).A).rank = (I i).n)
    (h : ∀ i, RankMinors (I i).A 3) :
    Computes E (fun i ↦ Ready (I i)) := by
  obtain ⟨U,hu,ok⟩ := normalizeAct (A := fun i ↦ (I i).A) u x.fst hr h
  have ha := productAct u x.fst hu
  have hw := costAct u hu x.snd.snd
  obtain ⟨out,ho,done⟩ := prepareAct u ha x.snd.fst hw
    (fun i ↦ (ok i).full) (fun i ↦ (ok i).minors)
  exact ⟨_,hu.pair (ha.pair (hw.pair ho)),fun i ↦ ⟨_,_,rfl,ok i,done i⟩⟩

/-- For positive column dimension the first cost denominator initializes
the model. The empty problem is handled directly by the final solver. -/
theorem prepare :
    ∃ (q : ICode) (d e : ℕ), ∀ I : TrimodularIP.Instance, 0 < I.n →
      (overQ I.A).rank = I.n → RankMinors I.A 3 →
      Runs q d e (I.m + I.n) I.input (Ready I) := by
  let S := {I : TrimodularIP.Instance // 0 < I.n ∧ (overQ I.A).rank = I.n ∧ RankMinors I.A 3}
  let N := fun i : S ↦ i.val.m + i.val.n
  let src := fun i : S ↦ i.val.input
  have h : Time N (fun i ↦ (src i).words) := inputWords.pull (fun i : S ↦ i.val)
  let D := make N src h
  have a : Act D src := Act.arg _ rfl
  have u := seedOfFractions (w := fun i : S ↦ i.val.c) a.snd.snd (fun i ↦ i.2.1)
  obtain ⟨z,hz,ok⟩ := inputAct (I := fun i : S ↦ i.val) u a (fun i ↦ i.2.2.1)
    (fun i ↦ i.2.2.2)
  obtain ⟨q,d,e,r⟩ := Act.finish (N := N) (src := src) (h := h)
    (accept := fun i ↦ Ready i.val) hz ok
  exact ⟨q,d,e,fun I hp hr hm ↦ r ⟨I,hp,hr,hm⟩⟩

end GroupOptimization.TrimodularIP.Short.Basis
