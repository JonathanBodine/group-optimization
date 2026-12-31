import GeneralDeltaChallenges.QuotientList

/-! # Connected components of the dual of the private sections -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def Clean [Fintype E] (U : Space E) (t : E → C) :=
  ∀ e, Clique.Component (dual (pieces U t)) (fiber t (t e))

def Refine : Prop :=
  ∀ {E C : Type} [Fintype E] (U : Space E) (t : E → C),
    ∃ p : E → E, Clique.Refines p t ∧ pieces U p = pieces U t ∧ Clean U p

def Inherited : Prop :=
  ∀ {E C I : Type} [Fintype E] (U : Space E) (t : E → C) (p : E → I),
    Clique.Refines p t → pieces U p = pieces U t →
    ∀ e, cutOrder U (fiber p (p e)) ≤ cutOrder U (fiber t (t e))

def FrameOn : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Clean U t → Shows U t s f → Frame t s (product U t) f

def ConnectedGraph : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop),
    Regular U → Flag.Tangle U 10 P →
    ∃ (W : Space E) (C M : Type) (_ : Fintype C) (_ : Fintype M) (t : E → C)
      (p : E → E) (s : M → E) (f : Bits E →ₗ[ZMod 2] Bits M),
      Polarity U W ∧ Partition U P 2 t ∧ Clique.Refines p t ∧ pieces W p = pieces W t ∧
      Clean W p ∧ (∀ i, cutOrder W (fiber p i) ≤ 2) ∧ Shows W p s f ∧
      Frame p s (product W p) f ∧ Clique.Graphical (W.map f)

end GroupOptimization.GeneralDeltaIP.QuotientDevice
