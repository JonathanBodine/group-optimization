import GeneralDeltaIP.AstraPricing.Peak

/-! # Arithmetic programs for a pair of opposite slope envelopes -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Pricing

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset

namespace FM

variable {m k : ℕ}

variable {Ω : Type} {E : Env Ω} {M : Ω → ℕ}
variable {U W : ∀ i, Vec ℤ (M i)}

def Ratio.encode (r : Ratio) : Value := .pair (.rat r.n) (.rat r.d)

theorem winnerCode (h : ∀ i, ∃ j, 0 < U i j)
    (x : SP E (fun i ↦ .integerVector (U i))) (y : SP E (fun i ↦ .integerVector (W i))) :
    SP E (fun i ↦ .idx (pick (winner _ (W i) (h i))).val) := by
  refine x.len.selectIndex (R := fun i ↦ Wins (U i) (W i)) (fun i ↦ winner _ _ (h i)) ?_
  intro F l j
  have u := (x.pull l).entry (j := fun i ↦ i.2) j
  have w := (y.pull l).entry (j := fun i ↦ i.2) j
  have other : SP F (fun i ↦ .bit (decide (∀ a, 0 < U i.1 a →
      W i.1 a * U i.1 i.2 ≤ W i.1 i.2 * U i.1 a))) := by
    refine (x.len.pull l).all (R := fun i a ↦ 0 < U i.1 a →
      W i.1 a * U i.1 i.2 ≤ W i.1 i.2 * U i.1 a) ?_
    intro G r a
    have v := (x.pull (r.trans l)).entry (j := fun i ↦ i.2) a
    have t := (y.pull (r.trans l)).entry (j := fun i ↦ i.2) a
    exact (((Run.zeroQ G).ltQ v).imp ((t.mulQ (u.pull r)).leQ ((w.pull r).mulQ v))).iff
      fun _ ↦ by norm_cast
  exact (((Run.zeroQ F).ltQ u).conj other).iff fun i ↦ by simp [Wins]

theorem peakCode (x : SP E (fun i ↦ .integerVector (U i)))
    (y : SP E (fun i ↦ .integerVector (W i))) :
    SP E (fun i ↦ (ceilZero (U i) (W i)).encode) := by
  have u := Paper.S1.Slice.prependZ (x := fun _ ↦ 1)
    ((Run.oneQ E).congr fun _ ↦ by simp) x
  have w := Paper.S1.Slice.prependZ (x := fun _ ↦ 0)
    ((Run.zeroQ E).congr fun _ ↦ by simp) y
  have a := winnerCode (fun i ↦ ⟨0,by simp⟩) u w
  exact (w.entry a).both (u.entry a)

theorem betweenCode (x : SP E (fun i ↦ .integerVector (U i)))
    (y : SP E (fun i ↦ .integerVector (W i))) :
    SP E (fun i ↦ (between (U i) (W i)).encode) := by
  have nx : SP E (fun i ↦ .integerVector (-U i)) := by
    refine x.len.vector fun _ l j ↦ ?_
    exact ((x.pull l).entry j).negQ.congr fun _ ↦ by simp
  have a := peakCode x y
  have b := peakCode nx y
  refine ((a.fst.eqQ (Run.zeroQ E)).ite (b.fst.negQ.both b.snd) a).congr fun i ↦ ?_
  by_cases e : (ceilZero (U i) (W i)).n = 0 <;> simp [between,e,Ratio.encode]

end FM

end GroupOptimization.GeneralDeltaIP.Astra.Pricing
