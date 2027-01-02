import GroupOptimization.DeltaModularIP.LargeCliquesGridsAndWalls.Definitions
import GroupOptimization.DeltaModularIP.Shared.Binary.WidthBalanced

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Module Function Filter
open scoped Classical
local notation "𝔽₂" => ZMod 2
open Cliques Shared

/-- Lemma 7.13 (Small sides force large branch-width). If the branch-width
is at most w and the smaller shores are controlled by s, then |E| ≤ 3s(w). -/
theorem smallSidesForceLargeBranchWidth {E : Type} [Fintype E] (V : BinarySpace E)
    (hE : 2 ≤ Nat.card E) (s : ℕ → ℕ) (hs : Monotone s) (hS : SmallSides V s)
    (w : ℕ) (hw : branchWidth V ≤ w) : Nat.card E ≤ 3 * s w := by
  obtain ⟨S, hc, hb⟩ := Binary.balanced_cut V hE
  rw [← conn_eq, ← branchWidth_eq] at hc
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hb
  exact hb.trans (Nat.mul_le_mul_left 3 ((hS S).trans (hs (hc.trans hw))))

end GroupOptimization.DeltaModularIP
end
