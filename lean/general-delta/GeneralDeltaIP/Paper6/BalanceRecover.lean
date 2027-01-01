import GeneralDeltaIP.Paper6.BalanceBids

/-! # Feasible table choices project to affordable component bids -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Balance

open Finset GroupSFM GroupSFM.Machine GroupConstrainedIP FlowPrivate Terminals Flow.Tables
open Paper.S6.Compact Graphic.Grid TrimodularIP.PriceReduction
open scoped Classical



namespace Bids

variable {J : Task} (R : Bids J)

def bid (z : Pick J.T) : Choice J := fun b ↦
  J.L.e.symm (Flow.Tables.mark (J.partMenu b) (J.trim b z))

theorem project (ok : R.Correct) (z : Pick J.T)
    (live : total J.A J.T z = J.d) (h : Flow.Tables.mark J.T z = J.L.r) :
    total R.final.A R.final.T (bid z) = R.final.d ∧
      Flow.Tables.mark R.final.T (bid z) = J.L.r ∧
      cost R.final.T (bid z) ≤ cost J.T z := by
  have eq (b) : J.L.e (bid z b) = Flow.Tables.mark (J.partMenu b) (J.trim b z) :=
    J.L.e.apply_symm_apply _
  have a (b) := (ok b (bid z b)).2 (J.trim b z) ((J.trim_all z).mp live b) (eq b).symm
  refine ⟨(R.balance_iff _).mpr (fun b ↦ (a b).1),?_,?_⟩
  · change ∑ b, J.L.e (bid z b) = J.L.r
    simp_rw [eq]
    exact (J.total_gain z).trans h
  rw [← J.total_cost]
  exact Finset.sum_le_sum fun b _ ↦ (a b).2

theorem recover (ok : R.Correct) {yes : Prop} {y : Choice J}
    (a : answer R.final.A R.final.T R.final.d R.final.L.r yes y) :
    answer J.A J.T J.d J.L.r yes (R.join y) := by
  refine ⟨fun h ↦ R.recovers ok y (a.1 h).1 (a.1 h).2,?_⟩
  intro z live h
  obtain ⟨hl,hm,hc⟩ := R.project ok z live h
  obtain ⟨hh,h'⟩ := a.2 (bid z) hl hm
  rw [R.join_cost]
  exact ⟨hh,h'.trans hc⟩

def encode : Value := .vec (J.n+1) fun b ↦ .vec J.L.m fun t ↦
  output (J.partMenu b) (R.yes b t) (R.x b t)

end Bids
end GroupOptimization.GeneralDeltaIP.Paper.S6.Balance
