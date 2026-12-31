import GeneralDeltaIP.TreeReads.Results
import GeneralDeltaIP.ReduceProducts.Results
import GeneralDeltaIP.PassChoice.Results
import GeneralDeltaIP.PassParts.Results
import GeneralDeltaIP.PassParallel.Results

/-! # Reducing the entire tree to independent assertions on a single stack -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

open DisplayTree Terminals Binary

theorem treeLaws : TreeLaws := by
  intro P base h
  induction h with
  | zero => exact base
  | succ h ih => exact admitsEither _ _ base (together _ _ ih ih)

private theorem emptyWing (q : ℕ) (X : Rational 0) : WingFamily q 0 X := by
  obtain ⟨T,hT⟩ := Cap.exists_presentation X
  rw [← hT.2]
  apply wingRegular
  exact (integralKernel T).mp fun _ _ ↦ ⟨0,mulVec_zero _,fun j ↦ Fin.elim0 j⟩

theorem bothCases : BothCases := by
  intro solve q h a d hd
  obtain ⟨P,adm,rep⟩ := solve q
  have read := treeReads _ _ (orientation rep) (fun X ↦ Or.inl (emptyWing q X)) h
  obtain ⟨B,pos,split⟩ := splitting _ (treeLaws _ (admitsEither _ _ (wings q) adm) h) a d hd
  refine ⟨B,pos,?_⟩
  rintro n s r T W le fr ⟨z,ok⟩
  exact split T W le fr (read _ _ z ok)

theorem priceReduction : PriceReduction :=
  fun solve ↦ reduceProducts (bothCases solve)

end GroupOptimization.GeneralDeltaIP.Terrain
