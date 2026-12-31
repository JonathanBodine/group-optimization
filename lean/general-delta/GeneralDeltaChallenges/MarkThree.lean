import GeneralDeltaChallenges.MarkRigid

/-! # Connectivity of a smallest minor retaining all marked triples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

def Three : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι), Smallest B e → ThreeConnected B

def OneMark : Prop :=
  ∀ {ι C : Type} [Fintype ι] [Fintype C] (B : Submodule (ZMod 2) (ι → ZMod 2))
    (e : C → Fin 3 → ι) (X : Set ι), Smallest B e → ThreeConnected B →
    cutOrder B X = 2 → 2 < rk B X → 2 < rk B Xᶜ →
    Clean e univ X → (side e univ X).card = 1 → False

end GroupOptimization.GeneralDeltaIP.Mark
