import GeneralDeltaChallenges.CenterPrice
import GeneralDeltaIP.Pricing.WeightsMath
import GeneralDeltaIP.Cap.Bounds
import GeneralDeltaIP.Uniform.Solver

/-! # Calling a base solver from the binary equation interface

The two finite endpoints of each pin become a box. The solver needs
only the cost numerators and a constant bit in the display slot.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Gain

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

namespace CenterPrice

variable {D g a : ℕ}

abbrev Request (D g a : ℕ) := {J : Center.Data // Pricing.Eligible D g a J}

variable (R : Request D g a)

def base : Base :=
  ⟨R.val.n, R.val.p, R.val.sys.T, R.val.sys.b, R.val.L, .bit false⟩

theorem ready : (base R).Ready (closeDisplay a) D g :=
  ⟨R.property.full, Cap.rho_le_iff.mpr R.property.cap, R.property.order, R.property.near⟩

def box : Box R.val.n where
  lower j := (R.val.sys.lower j).getD 0
  upper j := (R.val.sys.upper j).getD 0
  bounds j := by
    rcases R.property.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [l,u]

def query := (base R).input (box R) R.val.c.num

def valid (out : Value) := ∃ z, out = Value.ipAnswer z ∧ R.val.problem.Correct z

theorem feasible (x : Fin R.val.n → ℤ) :
    (base R).feasible (box R) x ↔ R.val.problem.Feasible x := by
  have finite (j : Fin R.val.n) :
      R.val.sys.lower j = some ((box R).lower j) ∧
      R.val.sys.upper j = some ((box R).upper j) := by
    rcases R.property.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [box,l,u]
  constructor
  · rintro ⟨hx,he,ht⟩
    refine ⟨⟨he,?_,?_⟩,ht⟩
    · exact fun j _ eq ↦ (Option.some.inj ((finite j).1.symm.trans eq)) ▸ (hx j).1
    exact fun j _ eq ↦ (Option.some.inj ((finite j).2.symm.trans eq)) ▸ (hx j).2
  rintro ⟨⟨he,hl,hu⟩,ht⟩
  exact ⟨fun j ↦ ⟨hl j _ (finite j).1,hu j _ (finite j).2⟩,he,ht⟩

/-- Base pricing already reports infeasibility in the required format.
On success insert the flag for a minimizer. -/
theorem decode {out : Value} (h : (base R).optimal (box R) R.val.c.num out) :
    ∃ (t : Bool) (v : Value), out = .pair (.bit t) v ∧
      valid R (.pair (.bit t) (if t then .pair (.bit false) v else v)) := by
  rcases h with ⟨he,hn⟩ | ⟨x,he,hx,hm⟩
  · exact ⟨false,.bit false,he,.infeasible,rfl,fun y hy ↦ hn ⟨y,(feasible R y).mpr hy⟩⟩
  refine ⟨true,.integerVector x,he,.optimal x,rfl,(feasible R x).mp hx,?_⟩
  intro y hy
  have le := hm y ((feasible R y).mpr hy)
  exact (Pricing.evaluate_integral _ R.property.integral x).trans_le
    ((Int.cast_le.mpr le).trans_eq (Pricing.evaluate_integral _ R.property.integral y).symm)

private theorem box_width : (box R).input.width ≤ 3 := by
  refine max_le (Value.rats_width fun j ↦ ?_) (Value.rats_width fun j ↦ ?_)
  · rcases R.property.pins j with ⟨l,_⟩ | ⟨l,_⟩ | ⟨l,_⟩ <;>
      simp only [box,l,Option.getD_some] <;> decide
  rcases R.property.pins j with ⟨_,u⟩ | ⟨_,u⟩ | ⟨_,u⟩ <;>
    simp only [box,u,Option.getD_some] <;> decide

theorem query_width : (query R).width ≤ R.val.input.width + 3 := by
  have small : 3 ≤ R.val.input.width + 3 := Nat.le_add_left ..
  have orig : R.val.input.width ≤ R.val.input.width + 3 := Nat.le_add_right ..
  generalize R.val.input.width + 3 = b at *
  simp only [Center.Data.input,Value.fractions,Value.width,max_le_iff] at orig
  obtain ⟨hl,hm,hb,_,_,hc,_⟩ := orig
  have unit : (Seed.seed true).width ≤ 3 := by decide
  have tag : (Value.bit false).width ≤ 3 := by decide
  exact max_le (unit.trans small) (max_le (max_le hm hb)
    (max_le (tag.trans small) (max_le hl (max_le ((box_width R).trans small) hc))))

private theorem empty_cap (hn : R.val.n = 0) : Cap.AtMost (Cap.rowSpace R.val.sys.T) 1 := by
  have hz : Cap.rowSpace R.val.sys.T = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    change x = 0
    funext j
    have := j.isLt
    omega
  rw [hz, Cap.atMost_bot_iff]

variable {Ω : Type*} {E : Env Ω} {F : Ω → Request D g a}

private theorem endpoints {n : Ω → ℕ} {v : ∀ i, Fin (n i) → Option ℤ}
    (h : SP E (fun i ↦ .ends (v i))) :
    SP E (fun i ↦ .integerVector (fun j ↦ (v i j).getD 0)) := by
  refine h.len.vector fun _ r hj ↦ ?_
  exact ((h.pull r).get (i := fun j ↦ j.2) hj).snd

theorem encode (seed : Act E (fun _ ↦ Seed.seed true))
    (arg : Act E (fun i ↦ (F i).val.input)) : Act E (fun i ↦ query (F i)) := by
  have eq := arg.snd
  have ends := eq.snd.snd
  have lo := mapAct seed ends.fst fun _ h ↦ endpoints h
  have hi := mapAct seed ends.snd.fst fun _ h ↦ endpoints h
  exact seed.pair ((eq.fst.pair eq.snd.fst).pair
    ((Act.bool seed.fst false).pair (arg.fst.pair ((lo.pair hi).pair ends.snd.snd.fst))))

private theorem positive (solve : BasePricingAt (closeDisplay a) D g)
    (arg : Act E (fun i ↦ (F i).val.input))
    (width : Time E.N (fun i ↦ (F i).val.input.width))
    (hn : ∀ i, 0 < (F i).val.n) : Computes E (fun i ↦ valid (F i)) := by
  have seed := seedOfFractions (w := fun i ↦ (F i).val.c) arg.snd.snd.snd.snd.snd hn
  have data := encode (F := F) seed arg
  have bound := (width.add (.const 3)).mono fun i ↦ query_width (F i)
  have time : Time E.N (fun i ↦ cost (query (F i))) := (wordBound data).add bound
  obtain ⟨q,d,e,run⟩ := solve
  obtain ⟨out,code,ok⟩ := subroutine data time fun i ↦
    run (base (F i)) (ready (F i)) (box (F i)) (F i).val.c.num
  choose t v he hv using fun i ↦ decode (F i) (ok i)
  refine ⟨_,?_,hv⟩
  exact mapAct seed (actCongr code he) fun H h ↦
    h.fst.both (h.fst.holds.ite ((Run.no H).both h.snd) h.snd)

/-- Without a cost denominator the row space has cap one, so the uniform
equation algorithm can run directly on the original input. -/
theorem execute (solve : BasePricingAt (closeDisplay a) D g)
    (arg : Act E (fun i ↦ (F i).val.input))
    (size : Time E.N (fun i ↦ (F i).val.size + (F i).val.input.width)) :
    Computes E (fun i ↦ valid (F i)) := by
  let C := fun i ↦ (F i).val.n = 0
  refine branchAct (C := C) arg.snd.snd.snd.snd.snd.fst.len.empty ?_ ?_
  · obtain ⟨q,d,e,run⟩ := Pricing.uniformEquations g
    have dim : Time E.N (fun i ↦ (F i).val.size) := size.mono fun _ ↦ Nat.le_add_right ..
    exact subroutine (actOn arg C) (dim.pull Subtype.val) fun i ↦
      run (F i.val).val (F i.val).property.full (empty_cap (F i.val) i.property)
        (F i.val).property.order
  have width : Time E.N (fun i ↦ (F i).val.input.width) := size.mono fun _ ↦ Nat.le_add_left ..
  exact positive (F := fun i : {i // ¬ C i} ↦ F i.val) solve
    (actOn arg (fun i ↦ ¬ C i)) (width.pull Subtype.val) (fun i ↦ Nat.pos_of_ne_zero i.property)

end CenterPrice

open CenterPrice

theorem centerPrice : CenterPrice := by
  intro D g a solve
  let N := fun R : Request D g a ↦ R.val.size + R.val.input.width
  let src := fun R : Request D g a ↦ R.val.input
  have words : Time N (fun R ↦ (src R).words) := by
    have dim : Time N (fun R ↦ R.val.size) := Small.base.mono fun _ ↦ Nat.le_add_right ..
    obtain ⟨b,hb⟩ := Time.bound centerInputWords
    exact ((dim.add (.const 2)).pow b).mono fun R ↦ hb R.val
  let E := make N src words
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨_,code,ok⟩ := execute (F := id) (E := E) solve arg Small.base
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words)
    (accept := valid) code ok
  exact ⟨q,d,e,fun J h ↦ run ⟨J,h⟩⟩

end GroupOptimization.GeneralDeltaIP.Gain
