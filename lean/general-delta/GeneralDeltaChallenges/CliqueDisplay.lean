import GeneralDeltaChallenges.CliqueClean

/-! # The spanning case and reversal of pins for a specified clique -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E V M : Type} {U W : Space E} {B : Relations.Rel E M} {Q P : Set E}
    {n D b l : ℕ} {q : Edge n → E}

def Specified (U : Space E) (q : Edge n → E) (P : Set E) :=
  Injective q ∧ Disjoint (Set.range q) P ∧ Replication.copies (center U P) q = gradient n

def Total (U : Space E) (q : Edge n → E) := ∀ x ∈ U, (∀ e, x (q e) = 0) → x = 0

def CompleteAt (U : Space E) (q : Edge n → E) :=
  Injective q ∧ Replication.copies U q = gradient n ∧ Total U q

def WithCap [Fintype E] (D : ℕ) (U : Space E) :=
  ∃ L : Submodule ℚ (E → ℚ), rho L ≤ D ∧ modTwo L = U

def Display [Fintype E] (U : Space E) (Q : Set E) (b l : ℕ) :=
  ∃ (C M : Type) (_ : Fintype C) (_ : Fintype M) (tag : E → C)
    (A W : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    W ≤ U ∧ distance U W ≤ b ∧ dual W = A ⊓ LinearMap.ker f ∧ Pair.Cells A tag f ∧
      Pair.Marked tag Q l

def Locate : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ), HasMinor U (gradient n) →
    ∃ (q : Edge n → E) (P : Set E), Specified U q P

def CompletePins : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (n : ℕ) (q : Edge n → E) (P : Set E),
    Specified U q P → ∃ H, P ⊆ H ∧ Specified U q H ∧ Total (center U H) q

def PinCap : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (D : ℕ) (P : Set E),
    WithCap D U → WithCap D (center U P)

def UnpinCost : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (Q : Set E) (e : E) (b l : ℕ),
    Display (center U {e}) Q b l → Display U Q (b+1) l

end GroupOptimization.GeneralDeltaIP.Clique
