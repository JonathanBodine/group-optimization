import GeneralDeltaChallenges.BalancedMatchings
import GroupOptimization.EP.GainGraph

/-!
# A graph on two copies of the channels

Each original arc goes from the first copy to the last copy. The
uncharged return arcs join any two channels at a common vertex.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.Channels

open GainGraphs Finset
open scoped Classical

variable {C V A H : Type} [AddCommGroup H]

variable (P : Channels C V A)

/-- Return arcs in the split graph. -/
abbrev Link := {e : C × C // P.vertex e.1 = P.vertex e.2}

def graph (tag : A → H) : GainMultidigraph (C ⊕ C) (A ⊕ P.Link) H where
  tail := Sum.elim (fun a ↦ Sum.inl (P.first a)) (fun e ↦ Sum.inr e.val.1)
  head := Sum.elim (fun a ↦ Sum.inr (P.last a)) (fun e ↦ Sum.inl e.val.2)
  gain := Sum.elim tag (fun _ ↦ 0)

/-- Forget which copy of a channel was used. -/
def forget : C ⊕ C → C := Sum.elim id id

end GroupOptimization.GeneralDeltaIP.Packing.Channels
