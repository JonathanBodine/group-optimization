import GeneralDeltaChallenges.QuotientDevice

/-! # Exposing all nonzero readings of the quotient on each block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Focus Device

variable {E M C I V : Type} {S T : Set E} {U Y X : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def spanInput (R : Relations.Rel E I) (U : Space E) :=
  (R ⊓ U.comap (phys E I)).map (marks E I)

def Feed : Prop :=
  ∀ {E I : Type} (R : Relations.Rel E I) (U : Space E),
    fiberZero R ≤ U → U ≤ R.map (phys E I) → feed R (spanInput R U) = U

def Extract : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] [Fintype C]
    (U : Space E) (t : E → C) (u : I → C) (R : Relations.Rel E I),
    Inputs t u R → fiberZero R ≤ U → U ≤ R.map (phys E I) →
    ∃ (M : Type) (_ : Fintype M) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Listed t s (R.map (phys E I)) f ∧ R.map (phys E I) ⊓ LinearMap.ker f = fiberZero R ∧
      Compression U (U.map f)

structure Shows [Fintype E] (U : Space E) (t : E → C) (s : M → C)
    (f : Bits E →ₗ[ZMod 2] Bits M) : Prop where
  list : Listed t s (product U t) f
  zero : product U t ⊓ LinearMap.ker f = pieces U t
  realized : Compression U (U.map f)

def Display : Prop :=
  ∀ {E C : Type} [Fintype E] [Fintype C] (U : Space E) (t : E → C),
    (∀ c, cutOrder U (fiber t c) ≤ 2) →
    ∃ (M : Type) (_ : Fintype M) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M), Shows U t s f

def Graph : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (U : Space E) (t : E → C) (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
    Shows U t s f → Clique.Graphical (U.map (tests (dual (pieces U t)))) →
      Clique.Graphical (U.map f)

def InPolarity : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E → Prop),
    Regular U → Flag.Tangle U 10 P →
    ∃ (W : Space E) (C M : Type) (_ : Fintype C) (_ : Fintype M) (t : E → C)
      (s : M → C) (f : Bits E →ₗ[ZMod 2] Bits M),
      Polarity U W ∧ Partition U P 2 t ∧ Shows W t s f ∧ Clique.Graphical (W.map f)

end GroupOptimization.GeneralDeltaIP.QuotientDevice
