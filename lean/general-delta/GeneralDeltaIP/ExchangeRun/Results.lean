import GeneralDeltaChallenges.ExchangeCount
import GeneralDeltaIP.ExchangeToModel.Results
import GeneralDeltaIP.ExchangeWitness.Results
import GeneralDeltaIP.ExchangeFactor.Results

/-! # Turning a tested path into independent reading positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

theorem run : PathExchange.Exchange := by
  intro F E V _ _ _ a z D f L H proj bypass tested
  obtain ⟨J,inst,s,C,inj,card,ind,rows⟩ :=
    coordinates (off F (Steps D) ℚ (dual L) H) (along F ℚ D f) (rhs F ℚ a z D f)
      (factors a z D f L H tested)
  obtain ⟨neutral,eq⟩ := toModel a z D f L H s C inj proj ind rows
  refine ⟨J,inst,C,card.trans_le (stepRank a z D f L H),neutral,?_,?_⟩
  · rw [← eq]
    exact minorStep D L H f s inj
  intro v ha hz odd
  exact ⟨witness a z D f L H s C rows v ha hz odd,
    sumRule a z D f L H s C inj proj bypass eq v ha hz⟩

end GroupOptimization.GeneralDeltaIP.PathExchange
