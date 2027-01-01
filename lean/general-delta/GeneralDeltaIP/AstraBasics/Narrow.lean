import GeneralDeltaIP.AstraBasics.Radius
import GeneralDeltaIP.AstraBasics.Metric

/-! # The clipping algorithms on the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open GroupConstrainedIP.Certificates Intervals TrimodularIP.Program Paper.S1

namespace RawBox

variable {Ω : Type*} {E : Env Ω} {U : Ω → RawBox} {g : ℕ} {C : Ω → ℕ}

theorem lpCode (a : SP E (fun i ↦ (U i).input)) :
    SP E (fun i ↦ (U i).lp.input) := by
  have v := a.snd.snd.snd
  have c := integralCode (negProgram (b := fun i ↦ (U i).c) v.snd.snd.snd)
  have f : SP E (fun i ↦ .mat (overQ (U i).convert.mat)) := convertCode (U := U) a
  have b : SP E (fun i ↦ .idx (U i).convert.r) := by
    refine (f.greedyOrder f.len.empty (fun i ↦ ?_)).len
    refine Eq.trans ?_ (U i).convert_ok.dim
    rw [← (U i).convert_ok.2, rank_eq_finrank_span_cols]
    rfl
  have t : SP E (fun i ↦ .integerMatrix (U i).convert.matᵀ) := f.transposed b
  refine (Run.yes E).both (a.snd.fst.both (v.snd.fst.both
    (v.snd.snd.fst.both (c.both (Run.both (P := fun _ _ ↦ True) ?_ v.fst)))))
  exact b.vec fun _ l j ↦ integralCode ((t.pull l).get (i := fun i ↦ i.2) j)

theorem clipAct (a : Act E (fun i ↦ (U i).input)) (index : Act E (fun i ↦ .idx (C i)))
    (hg : 1 ≤ g) (m : ∀ i, (U i).L.m ≤ g) (hc : ∀ i, (U i).CircuitBound (C i)) :
    Computes E fun i ↦ (U i).Clipped ((U i).radius g (C i)) := by
  obtain ⟨s,ok,prog⟩ := lpProgram OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  refine ⟨_,?_,fun i ↦ clip_ok ok (m i) (hc i)⟩
  refine computeAct a.fst (a.pair index) fun D hs h ↦ ?_
  have u := lpCode (U := U) h.fst
  have msg := single (I := fun i ↦ (U i).lp) ok prog u
  have r : SP D (fun i ↦ .idx ((U i).radius g (C i))) := by
    have dim := u.snd.snd.snd.snd.snd.fst.len
    refine ((dim.add (Run.const D (g-1))).mul h.snd).congr fun i ↦ ?_
    rw [RawBox.radius, (U i).convert_ok.dim, Nat.add_sub_assoc hg]
  exact cut (W := fun i ↦ witness (U i).lp.c (plan s (U i).lp))
    (z := fun i ↦ status (plan s (U i).lp)) hs msg r

end RawBox

theorem circuitClipping : CircuitClipping := by
  refine ⟨RawBox.proximity, fun g hg ↦ ?_⟩
  let Ω := {p : ℕ × RawBox // 1 ≤ p.1 ∧ p.2.L.m ≤ g ∧ p.2.CircuitBound p.1}
  let I : Ω → RawBox := fun i ↦ i.val.2
  let C : Ω → ℕ := fun i ↦ i.val.1
  let N := fun i ↦ (I i).n + (I i).m + C i
  let src := fun i ↦ (I i).input.pair (.idx (C i))
  have size : Time N (fun i ↦ (I i).n + (I i).m) := Small.base.mono fun _ ↦ Nat.le_add_right _ _
  have w := RawBox.words (U := I) (g := g) size (fun i ↦ i.2.2.1)
  have hw : Time N (fun i ↦ (src i).words) :=
    ((w.add Small.base).add (.const 2)).mono fun i ↦ by simp [src,Value.words,N]; omega
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨out,hout,ho⟩ := RawBox.clipAct (U := I) (C := C) arg.fst arg.snd hg
    (fun i ↦ i.2.2.1) (fun i ↦ i.2.2.2)
  obtain ⟨p,d,e,t⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i ↦ (I i).Clipped ((I i).radius g (C i))) hout ho
  exact ⟨p,d,e,fun C I c m h ↦ t ⟨(C,I),c,m,h⟩⟩

theorem narrowBoxes : NarrowBoxes := by
  intro D g _ hg
  let Ω := {I : RawBox // I.Promised D g}
  let I : Ω → RawBox := Subtype.val
  let N := fun i ↦ (I i).n + (I i).m
  let src := fun i ↦ (I i).input
  have hw := RawBox.words (U := I) (g := g) Small.base (fun i ↦ i.2.2)
  let E := make N src hw
  have arg : Act E src := Act.arg _ rfl
  have b (i) : (I i).CircuitBound D :=
    fun A ha c hc j ↦ (latticeDuality.2.2.2 A _ ha c hc j).trans (Cap.rho_le_iff.mpr i.2.1)
  obtain ⟨out,hout,ho⟩ := RawBox.clipAct (U := I) (C := fun _ ↦ D) arg
    (mapAct arg.fst arg fun F _ ↦ Run.const F D) hg (fun i ↦ i.2.2) b
  obtain ⟨p,d,e,t⟩ := Act.finish (N := N) (src := src) (h := hw)
    (accept := fun i ↦ (I i).Clipped ((I i).radius g D)) hout ho
  exact ⟨p,d,e,fun J h ↦ t ⟨J,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra
