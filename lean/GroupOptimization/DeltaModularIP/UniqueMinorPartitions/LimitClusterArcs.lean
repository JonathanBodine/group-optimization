import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LimitClusterArcsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.42, Step 4(d) (Arcs between clusters). If any arc points from Q to P,
no arc between the two clusters points back. -/
theorem limitClusterArcs {p h kTr : ℕ} (D : ReadingLimit p) (_rec : D.Recurrent h kTr)
    (P Q : Fin p) : D.Earlier P Q → ¬ D.Earlier Q P := by
  intro pq qp
  obtain ⟨irr,_,_,_,trans⟩ := Shared.Cross.beforeLaws _
    (limitConsecutiveJump_aux_order D _rec)
  exact irr _ (trans _ _ _ (limitClusterArcs_aux_before D _rec pq)
    (limitClusterArcs_aux_before D _rec qp))

end GroupOptimization.DeltaModularIP
end
