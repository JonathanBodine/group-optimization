import Challenges.DeltaModularIP.Shared.Blocks
import Challenges.DeltaModularIP.Shared.Flows
import Challenges.DeltaModularIP.Shared.PackingGains
import Challenges.DeltaModularIP.Shared.RootInequalities
import Challenges.DeltaModularIP.Shared.Tensors
import Challenges.DeltaModularIP.Shared.Words
import GroupOptimization.DeltaModularIP.Shared.ChartReach
import GroupOptimization.DeltaModularIP.Shared.CommonValuesOnTheCube
import GroupOptimization.DeltaModularIP.Shared.RowSpectrum
import GroupOptimization.GroupConstrainedIP.Lemmas.LinkageData

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

theorem exchangeProperty_aux_conformal {z d : Triple}
    (h : ∀ k, 0 ≤ z k * d k ∧ |z k| ≤ |d k|) : Polyhedra.ConformalTo z d := by
  intro k
  refine ⟨fun hk ↦ ?_, (h k).1⟩
  simpa [hk] using (h k).2

theorem exchangeProperty_aux_steps {G : Type} [AddCommGroup G] {C : TraceTable G}
    (hC : C.Exchange) {x y : Triple} {a b : G} {u v : ℚ}
    (hx : C.Offers x a u) (hy : C.Offers y b v) :
    ∃ (m : ℕ) (z : Fin m → Triple) (ι : Fin m → G) (c : Fin m → ℚ),
      (∑ l, z l) = y - x ∧ (∑ l, ι l) = b - a ∧ (∑ l, c l) = v - u ∧
      (∀ l, z l ∈ UnitTransferOrZero ∧
        ∀ k, 0 ≤ z l k * (y - x) k ∧ |z l k| ≤ |(y - x) k|) ∧
      ∀ J : Finset (Fin m), ∃ cost,
        C.Offers (x + ∑ l ∈ J, z l) (a + ∑ l ∈ J, ι l) cost ∧
        cost ≤ u + ∑ l ∈ J, c l := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, hj⟩ := hy
  simpa only [hi, hj] using hC i j

end GroupOptimization.DeltaModularIP
end
