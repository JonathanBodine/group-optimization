import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Contract
import TrimodularIP.Reduction.Lineality
import TrimodularIP.Reduction.Window
import TrimodularIP.Timing.ShiftCode

/-! # Round the inequalities and reverse the objective

All left-hand sides are integral, so rounding down preserves feasibility,
including for negative bounds. The same answer handles minimization after
negating the cost, including an unbounded answer with a direction.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Fractional.Instance

open Matrix IP Polyhedra TrimodularIP.Lineality TrimodularIP.Short

variable (I : Fractional.Instance)

/-- The matrix and both dimensions stay unchanged. -/
def reduce : TrimodularIP.Instance :=
  ⟨I.m,I.n,I.A,shift I.b.val,reverseCost I.c⟩

theorem feasible_iff (x : Vec ℤ I.n) :
    I.A *ᵥ x ≤ shift I.b.val ↔ I.Feasible x :=
  forall_congr' fun _ ↦ Int.le_floor

theorem correct_iff (a : Answer I.n) :
    I.reduce.Correct a ↔ I.Correct a := by
  cases a <;> simp only [TrimodularIP.Instance.Correct,Correct,Outcome,reduce,
    ← feasible_iff,evaluate_reverse,neg_le_neg_iff,neg_pos] <;> rfl

end GroupOptimization.DeltaModularIP.Shared.Fractional.Instance

/-! # Machine programs for rational right-hand sides and costs

On each nonempty array a positive denominator supplies the machine unit.
On an empty array the appropriate input vector already has the desired
value. The two branches are independent, so either dimension may vanish.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Fractional

open Polyhedra IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Lineality TrimodularIP.Short

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {v : ∀ i, Fractions (n i)}

/-- Compute floors by the integer quotients in the trimodular shift program. -/
theorem floorAct (h : Act E (fun i ↦ .fractions (v i))) :
    Act E (fun i ↦ .integerVector (shift (v i).val)) := by
  refine h.fst.len.byZero ?_ ?_
  · refine actCongr (actOn h.fst (fun i ↦ n i = 0)) fun i ↦ congrArg Value.integerVector ?_
    funext j
    have := i.property
    have := j.isLt
    omega
  · have w := actOn h (fun i ↦ n i ≠ 0)
    have u := seedOfFractions w (fun i ↦ Nat.pos_of_ne_zero i.property)
    exact computeAct u w (fun _ hs hw ↦ Translation.shiftCode hs hw)

/-- Flip only the numerators, without reducing fractions. -/
theorem reverseAct (h : Act E (fun i ↦ .fractions (v i))) :
    Act E (fun i ↦ .fractions (reverseCost (v i))) := by
  refine Act.pair ?_ h.snd
  change Act E (fun i ↦ .integerVector (-(v i).num))
  refine h.fst.len.byZero ?_ ?_
  · refine actCongr (actOn h.fst (fun i ↦ n i = 0)) fun i ↦ congrArg Value.integerVector ?_
    funext j
    have := i.property
    have := j.isLt
    omega
  · have w := actOn h (fun i ↦ n i ≠ 0)
    have u := seedOfFractions w (fun i ↦ Nat.pos_of_ne_zero i.property)
    exact mapAct u w.fst (fun _ hw ↦ negProgram hw)

theorem reduceAct {I : Ω → Fractional.Instance} (h : Act E (fun i ↦ (I i).input)) :
    Act E (fun i ↦ (I i).reduce.input) :=
  h.fst.pair ((floorAct h.snd.fst).pair (reverseAct h.snd.snd))

/-- The two extra denominator arrays contribute linearly many words. -/
theorem inputWords :
    Time (fun I : Fractional.Instance ↦ I.m + I.n) (fun I ↦ I.input.words) := by
  let sz := fun I : Fractional.Instance ↦ I.m + I.n
  have hm : Time sz Fractional.Instance.m := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have hn : Time sz Fractional.Instance.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (hn.add hn).add (.const 1)
  have col := (hm.add hm).add (.const 1)
  have mat := ((hm.mul row).add hm).add (.const 1)
  have rhs := (col.add col).add (.const 1)
  have cost := (row.add row).add (.const 1)
  simp only [Instance.input,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,Value.fractions,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (mat.add ((rhs.add cost).add (.const 1))).add (.const 1)

end GroupOptimization.DeltaModularIP.Shared.Fractional
