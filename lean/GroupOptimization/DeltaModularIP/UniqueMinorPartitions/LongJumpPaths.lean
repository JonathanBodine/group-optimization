import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.LongJumpPathsHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- Lemma D.34 (Long jump paths). Sufficiently large path-width forces m homogeneous
copies on n rows and n − 1 columns with jump Ψₙ. -/
theorem longJumpPaths (h n m : ℕ) (_hh : 1 ≤ h) (_hn : 3 ≤ n) (_hm : 1 ≤ m) :
    ∃ w : ℕ, ∀ {R C S T : Type} [Fintype R] [Fintype C] [Fintype S] [Fintype T]
      (B : ChartData R C S T), BorderedChart h B → w < pathWidth (identityRowSpace B.A) →
      ∃ (L : Blocks n (n - 1) S T) (rows : Fin m → Fin n → R) (cols : Fin m → Fin (n - 1) → C),
        Homogeneous B L rows cols ∧ L.Bplus + L.Bminus = Ψ n :=
  longJumpPaths_aux_all h n m _hn

end GroupOptimization.DeltaModularIP
end
