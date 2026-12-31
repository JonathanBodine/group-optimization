import GeneralDeltaIP.SwitchThin.Results
import GeneralDeltaIP.SwitchBlock.Results
import GeneralDeltaIP.SwitchUnits.Results
import GeneralDeltaIP.SwitchLists.Basic

/-! # Switching a complete bipartite array to a clique minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}

theorem twoLists : TwoLists := twoLists_of_one oneList

theorem force : Force := by
  intro m
  obtain ⟨p,q,thin⟩ := thinBlock m
  refine ⟨p,q,?_⟩
  intro E _ U free
  obtain ⟨X,Y,all⟩ := thin U free
  obtain ⟨b,c,pairs⟩ := diagonalBlock X Y
  exact ((all b c).trans pairs).trans (matchMinor m)

end GroupOptimization.GeneralDeltaIP.Switch
