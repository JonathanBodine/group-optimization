import GeneralDeltaIP.Paper6.ArityStarCode

/-! # Fixing all anchor labels and the common sign in binary time -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local

open Finset Matrix Module Binary Function Block
open Polyhedra Schur PortMinor PortSign Clique Relations
open scoped Classical

variable {h m n : ℕ} {B : Input h m n}

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open Number
open PathTest (points graph)

namespace Program

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {h n m v : Ω → ℕ}
  {B : ∀ i, Input (h i) (m i) (n i)}

theorem lastCode {a : ∀ i, Fin (m i) → Fin (v i+1)} {b : ∀ i, Fin (v i+1)}
    (arg : SP E (fun i ↦ points (a i))) (last : SP E (fun i ↦ .idx (b i).val)) :
    SP E (fun i ↦ points (Fin.lastCases (b i) (a i))) := by
  let f : ∀ i, Site (m i) → Fin (v i+1) := fun i ↦ Fin.lastCases (b i) (a i)
  refine join (m := m) (n := fun _ ↦ 1) (a := fun i j ↦ .idx (f i j).val) ?_ ?_
  · refine arg.congr fun i ↦ congrArg (Value.vec _) ?_
    funext j
    change _ = Value.idx (f i j.castSucc).val
    simp [f]
  refine Run.fixedVector fun j ↦ ?_
  fin_cases j
  refine last.congr fun i ↦ ?_
  change _ = Value.idx (f i (Fin.last (m i))).val
  simp [f]

theorem phaseCode {R : ∀ i, Profile (B i) (v i)} (arg : SP E (fun i ↦ profile (R i)))
    (md : SP E (fun i ↦ .idx (m i))) (nd : SP E (fun i ↦ .idx (n i))) :
    SP E (fun i ↦ .pair (profile (R i).selected) (points (R i).siteMap)) := by
  let u := fun i ↦ (R i).endpt (R i).z (R i).a ∘ Local.star
  let w := fun i ↦ (R i).endpt (R i).a (R i).z ∘ Local.star
  have f := arg.snd.snd.snd.fst
  have g := arg.snd.snd.snd.snd
  have U : SP E (fun i ↦ points (u i)) := starArray (R := R) (u := fun i ↦ (R i).z)
    (w := fun i ↦ (R i).a) arg g f md nd
  have W : SP E (fun i ↦ points (w i)) := starArray (R := R) (u := fun i ↦ (R i).a)
    (w := fun i ↦ (R i).z) arg f g md nd
  have u0 := U.get (i := fun i ↦ (R i).x0) (Run.zero E)
  have w0 := W.get (i := fun i ↦ (R i).x0) (Run.zero E)
  have w1 := W.get (i := fun i ↦ (R i).x1) (Run.one E)
  have positive : SP E (fun i ↦ .bit (decide (R i).keep)) := w0.eqFin w1
  have yes := lastCode (a := u) (b := fun i ↦ w i (R i).x0) U w0
  have no := lastCode (a := w) (b := fun i ↦ u i (R i).x0) W u0
  have adj : SP E (fun i ↦ profile (R i).turn) :=
    arg.fst.both (arg.snd.fst.both (arg.snd.snd.fst.both (g.both f)))
  refine ((positive.ite arg adj).both (positive.ite yes no)).congr fun i ↦ ?_
  by_cases h : (R i).keep
  · simp only [Plan.selected,Plan.siteMap,anchorMap,ite_eq_left h]
    rfl
  simp only [Plan.selected,Plan.siteMap,anchorMap,ite_eq_right h]
  rfl

end Program

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local
