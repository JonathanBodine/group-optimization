import GeneralDeltaIP.BoxCover.Accounts
import GeneralDeltaIP.ImplicationPins.Results
import GeneralDeltaIP.ThresholdMotion.Results
import GeneralDeltaIP.BoxTangent.Results
import GeneralDeltaIP.BoxGrid.Results
import GeneralDeltaIP.BoxIncrement.Results
import GeneralDeltaIP.BoxBackward.Results
import GeneralDeltaIP.BoxSplit.Results

/-! # Certifying a half-integral optimizer with few bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open Matrix
open Clause (Literal)

variable {V H : Type} {C : System V} {x t w : V → ℤ} {s : Step V}

theorem retain : Retain := by
  intro V H _ _ _ C w l x t good opt
  obtain ⟨s,close⟩ := find_step opt.1
  let R := s.rules C (grid t)
  have neg (N) (h : Motion.backward R N) : 0 ≤ ∑ i ∈ N, s.orient w i := by
    have le := nonpositive _ _ _ _ _ opt (backStep _ _ _ _ good.1 close opt.1 N h)
    rw [s.back_profit, neg_nonpos] at le
    exact_mod_cast le
  have zero (S) (h : Motion.safe R S) (sum : ∑ i ∈ S, s.orient l i = 0) :
      ∑ i ∈ S, s.orient w i ≤ 0 := by
    have label : tag l (x + s.offset S) = tag l x := by rw [s.tag_move, sum,add_zero]
    have le := good.2 _ (safeStep _ _ _ _ good.1 close opt.1 S h) label
    rw [dotProduct_add, s.profit_move] at le
    omega
  obtain ⟨T,sub,card,hit⟩ := Motion.controls R _ _ neg zero
  refine ⟨s.pins T, card_image_le.trans card, sufficient _ _ _ _ (relax opt.1 _) ?_⟩
  intro v hv
  obtain ⟨fix,mov,bd⟩ := splitStep _ _ _ _ good.1 close opt.1 T sub v hv
  rw [s.split_profit]
  exact add_nonpos (nonpositive _ _ _ _ _ opt fix) (Motion.thresholds R _ _ hit _ mov bd)

theorem halfGrid : HalfGrid := halfGridOfTangent nonpositive

theorem unique : Unique := uniqueOfGrid halfGrid

theorem cover : Cover := by
  rintro n H _ _ C w l x sep good ⟨z,opt⟩
  obtain ⟨t,_,rfl⟩ := halfGrid _ _ _ _ sep opt
  obtain ⟨P,bound,new⟩ := retain _ _ _ _ _ good opt
  refine ⟨P,bound,?_⟩
  intro u hu i
  exact near_grid (C := C) (x := x) (t := u)
    ((unique _ _ _ _ _ sep new hu) ▸ opt.1) i

end GroupOptimization.GeneralDeltaIP.Stable.Box
