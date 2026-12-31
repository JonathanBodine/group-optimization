import GeneralDeltaIP.CliqueTripleMinor.Select
import GeneralDeltaIP.CliqueTripleMinor.Shift
import GeneralDeltaIP.CliqueForest.Results

/-! # A doubled minor in one of three vector gain lists -/

namespace GroupOptimization.GeneralDeltaIP.Clique

theorem tripleMinor_of_forest : FindForest → ContractForest → TripleMinor := by
  intro find contract E I M _ _ _ k n U a b h β d C J q p lists sum pat
  obtain ⟨F,forest⟩ := find a b J
  choose θ fit using fun t ↦ TripleMinor.potentials forest (h t)
  choose P graphs using fun t ↦
    contract (U t) a b (h t) C J F q (θ t) (lists t) pat.toShape forest (fit t)
  obtain ⟨t,doubled⟩ := selectDoubles (n := n) _ _ graphs
    (TripleMinor.mismatch pat forest h β sum θ fit)
  exact ⟨t,P t,doubled⟩

theorem tripleMinor : TripleMinor := tripleMinor_of_forest findForest contractForest

end GroupOptimization.GeneralDeltaIP.Clique
