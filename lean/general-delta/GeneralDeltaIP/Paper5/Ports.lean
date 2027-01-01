import GeneralDeltaIP.Paper5.Sparse
import GeneralDeltaIP.Paper5.Move
import GeneralDeltaIP.Paper5.Balanced

/-! # Lemma 5.4 with the 2(m-1) threshold, arbitrary repetitions and original sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S5

open Matrix Finset GainGraphs GroupOptimization.GeneralDeltaIP.Flow Flow.Equality Flow.Wick
open scoped Classical

theorem ports : Ports := by
  intro k m _
  refine ⟨2 * portBound k m,?_⟩
  intro V I G _ _ _ _ w f γ τ size pack sep leaves att missing
  obtain ⟨X,b,prop⟩ := anyPorts size pack sep leaves missing
  obtain ⟨Y,lim,out,imp⟩ := moveCut (γ := γ) X sep leaves att
  exact ⟨Y,detected f γ τ X,lim.trans b,out,prop,fun L bal h ↦
    balancedSum bal (fun z hz ↦ imp _ _ _ (h z hz))⟩

end GroupOptimization.GeneralDeltaIP.Paper.S5
