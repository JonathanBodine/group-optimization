import GeneralDeltaIP.TerminalUnblocked.Results
import GeneralDeltaIP.TerminalMatchingPlane.Results
import GeneralDeltaIP.TerminalPaths.Results

/-! # Matching planes avoiding each requested split -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

theorem twoMatchings : TwoMatchings := by
  intro K _ _ _ N W _ _ X B v h face d dim sub large w sp x hx nz ne
  have le : B ≤ whole X B := le_sup_left
  have bits : support (h x) ⊆ roots N W :=
    (d.roots_iff face.pub (le hx)).mpr hx
  have small : Simple (h x) := by
    rw [d.acts _ hx]
    exact ((sp.2.2.2 x hx).mpr ne).terminal_map W
  have size := small.two (fun zero ↦ nz (d.inj (le hx) (le B.zero_mem)
    (zero.trans (map_zero _).symm)))
  have cover : support (h x) ⊆ covered X h := support_lin (sub hx)
  rcases pathsOrBlock X h (support (h x)) (roots N W \ support (h x))
      d.edges (cover.trans Set.subset_union_left) with bad|⟨g,send,inj⟩
  · exact (unblocked X B v h face d large _ bits size bad).elim
  exact traceMatching X B v h face d dim sub w sp x hx nz ne g send inj

end GroupOptimization.GeneralDeltaIP.Terminal
