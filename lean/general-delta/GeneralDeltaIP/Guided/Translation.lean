import GeneralDeltaChallenges.Guided
import GeneralDeltaIP.Pricing.WeightsMath
import GeneralDeltaIP.Cap.Bounds

/-! # Translating binary equation instances to comparison requests

The binary bounds make both endpoints finite. The comparison problem
uses their integer values and the original cost numerators. The integral
price hypothesis allows us to restore the original optimality condition.
-/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Pricing.Guided

open Matrix GroupSFM.Machine GroupConstrainedIP IP

structure Request (D g k a : ℕ) where
  J : Center.Data
  h : ℕ
  T : Matrix (Fin h) (Fin J.n) ℤ
  ok : Guided D g k a J T

namespace Request

variable {D g k a : ℕ} (R : Request D g k a)

def comparison : Gain.Comparison :=
  ⟨R.J.n,R.J.p,R.h,R.J.L,R.J.sys.T,R.J.sys.b,R.T⟩

theorem promised : R.comparison.Promised D g k a :=
  ⟨R.ok.full,R.ok.cap,R.ok.order,R.ok.basis,R.ok.tu,R.ok.near,R.ok.excess⟩

def box : Gain.Box R.J.n where
  lower j := (R.J.sys.lower j).getD 0
  upper j := (R.J.sys.upper j).getD 0
  bounds j := by
    rcases R.ok.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [l,u]

def input : Value := .pair R.J.input (.integerMatrix R.T)

def query : Value := R.comparison.input R.box R.J.c.num

def valid (out : Value) := ∃ z, out = Value.ipAnswer z ∧ R.J.problem.Correct z

theorem feasible (x : Fin R.J.n → ℤ) :
    R.comparison.feasible R.box x ↔ R.J.problem.Feasible x := by
  have finite (j : Fin R.J.n) :
      R.J.sys.lower j = some (R.box.lower j) ∧ R.J.sys.upper j = some (R.box.upper j) := by
    rcases R.ok.pins j with ⟨l,u⟩ | ⟨l,u⟩ | ⟨l,u⟩ <;> simp [box,l,u]
  constructor
  · rintro ⟨hx,he,ht⟩
    refine ⟨⟨he,?_,?_⟩,ht⟩
    · exact fun j _ eq ↦ (Option.some.inj ((finite j).1.symm.trans eq)) ▸ (hx j).1
    exact fun j _ eq ↦ (Option.some.inj ((finite j).2.symm.trans eq)) ▸ (hx j).2
  rintro ⟨⟨he,hl,hu⟩,ht⟩
  exact ⟨fun j ↦ ⟨hl j _ (finite j).1,hu j _ (finite j).2⟩,he,ht⟩

/-- Insert the negative direction flag on a successful comparison reply.
Infeasibility already has the required encoding. -/
theorem decode {out : Value} (h : R.comparison.optimal R.box R.J.c.num out) :
    ∃ (t : Bool) (v : Value), out = .pair (.bit t) v ∧
      R.valid (.pair (.bit t) (if t then .pair (.bit false) v else v)) := by
  rcases h with ⟨he,hn⟩ | ⟨x,he,hx,hm⟩
  · exact ⟨false,.bit false,he,.infeasible,rfl,fun y hy ↦ hn ⟨y,(R.feasible y).mpr hy⟩⟩
  refine ⟨true,.integerVector x,he,.optimal x,rfl,(R.feasible x).mp hx,?_⟩
  intro y hy
  have le := hm y ((R.feasible y).mpr hy)
  exact (evaluate_integral _ R.ok.integral x).trans_le
    ((Int.cast_le.mpr le).trans_eq (evaluate_integral _ R.ok.integral y).symm)

/-- With no variables the ambient row space is trivial, hence has cap one. -/
theorem empty_cap (hn : R.J.n = 0) : Cap.AtMost (Cap.rowSpace R.J.sys.T) 1 := by
  have hz : Cap.rowSpace R.J.sys.T = ⊥ := by
    refine eq_bot_iff.mpr fun x _ ↦ ?_
    change x = 0
    funext j
    have := j.isLt
    omega
  rw [hz, Cap.atMost_bot_iff]

end Request
end GroupOptimization.GeneralDeltaIP.Pricing.Guided
