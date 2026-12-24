import TrimodularIP.SearchCode.FractionSearch
import TrimodularIP.SearchCode.Compose

/-! # Lemma 3.1 with explicit fractions in every oracle call -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Margin.Problem

open GroupSFM.Machine GroupConstrainedIP GroupConstrainedIP.Certificates IP Code
open scoped Classical

variable {Ω : Type} {F : Ω → Problem}

/-- In dimension zero a nonempty projection contains the empty tuple.
The oracle may answer directly or certify emptiness by a positive margin. -/
theorem fractionZero (h : FractionOracle F) (hk : ∀ i, (F i).k = 0)
    (hne : ∀ i, (F i).P.points.Nonempty) :
    Procedure (fun i ↦ (F i).source) (fun i ↦ (F i).result) := by
  have emp (i) : IsEmpty (Fin (F i).k) := ⟨fun j ↦ by have := j.isLt; have := hk i; omega⟩
  let x := fun i ↦ (⟨0,0,fun j ↦ ((emp i).false j).elim⟩ : Fractions (F i).k)
  have mem (i) : liftQ (x i).val ∈ (F i).P.points := by
    have e : (x i).val = 0 := funext fun j ↦ ((emp i).false j).elim
    rw [e]
    exact (F i).zero_mem (hne i) (hk i)
  obtain ⟨q,d,e,hq⟩ := h
  have call : Procedure (fun i ↦ (F i).fractionQuery (x i))
      (fun i ↦ (F i).answers (x i).val) := ⟨q,d,e,fun i ↦ hq i _ (mem i)⟩
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have prep : Binary (fun i ↦ (F i).source) (fun i ↦ (F i).fractionQuery (x i)) := by
    refine arg.fst.pair (Binary.map arg.fst.fst arg.snd fun _ g ↦ ?_)
    have z := g.snd.snd.snd.len.zeroHeights
    exact z.both z
  obtain ⟨v,hv,ok⟩ := Procedure.iff_binary.mp (call.pre prep)
  choose a ha valid using ok
  refine (outputCode (r := a) arg.fst.fst (hv.congr ha)).result fun i ↦ ?_
  have hh := valid i
  cases he : a i with
  | inl b => rw [he] at hh; exact .inl ⟨b,rfl,hh⟩
  | inr c =>
    rw [he] at hh
    refine .inr ⟨rfl,Set.eq_empty_of_forall_notMem fun w hw ↦ ?_⟩
    have hc := hh.2 w hw
    have : IsEmpty (Fin (F i).k) := emp i
    norm_num [product] at hc

theorem fractionNonempty (h : FractionOracle F) (hint : ∀ i, (F i).P.Integral)
    (hne : ∀ i, (F i).P.points.Nonempty) :
    Procedure (fun i ↦ (F i).source) (fun i ↦ (F i).result) := by
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have hk := Binary.map arg.fst.fst arg.snd (fun _ g ↦ g.snd.snd.snd.len)
  refine Procedure.branch (C := fun i ↦ (F i).k = 0)
    (Binary.map arg.fst.fst hk fun D g ↦ g.eq (.zero D)) ?_ ?_
  · exact fractionZero (h.pull Subtype.val) (fun i ↦ i.2) (fun i ↦ hne i.1)
  exact fractionSearch (h.pull Subtype.val) (fun i ↦ hint i.1)
    (fun i ↦ Nat.pos_of_ne_zero i.2) (fun i ↦ hne i.1)

/-- Test the explicit projection for emptiness before any oracle call. -/
theorem fractionSeparation (h : FractionOracle F) (hint : ∀ i, (F i).P.Integral) :
    Procedure (fun i ↦ (F i).source) (fun i ↦ (F i).result) := by
  obtain ⟨s,ok,prog⟩ := lpProgram.{0} OAI.Optimization.LinearProgramming.strongly_polynomial_optimization
  have arg := Binary.arg (fun i ↦ .pair (Seed.seed true) (F i).data) (fun i ↦ (F i).P.encode)
  have test := Binary.map arg.fst.fst arg.snd (fun _ g ↦ testCode (P := fun i ↦ (F i).P) prog g)
  refine Procedure.branch test ?_ ?_
  · have no := Binary.map arg.fst.fst arg.snd fun D _ ↦ (Run.no D).both (.no D)
    refine (no.pull Subtype.val).result fun i ↦ .inr ⟨rfl,?_⟩
    exact Set.eq_empty_of_forall_notMem fun w hw ↦
      (((F i.1).P.test_iff ok).mpr ⟨w,(F i.1).sub hw⟩) i.2
  exact fractionNonempty (h.pull Subtype.val) (fun i ↦ hint i.1)
    (fun i ↦ ((F i.1).P.test_iff ok).mp i.2)

end GroupOptimization.TrimodularIP.Margin.Problem
