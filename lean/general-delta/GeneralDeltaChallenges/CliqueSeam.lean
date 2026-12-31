import GeneralDeltaChallenges.CliqueTerminalRepair

/-! # Pasting the repaired interior to exterior pair equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E T V : Type} {U X : Space E} {I : Set E} {B H : Relations.Rel E T}
    {a c : Bits E → T ⊕ V} {x : Bits E} {p : T → T} {m : Bits T} {v : Bits V}
    {z : Bits (E ⊕ T)} {b D : ℕ}

/-- The endpoint functions are queried only on elementary exterior words. -/
def Checks [Fintype E] (X : Space E) (a c : Bits E → T ⊕ V)
    (x : Bits E) (m : Bits T) (v : Bits V) :=
  ∀ y, Pair.Elementary X y →
    y ⬝ᵥ x = Sum.elim m v (a y) + Sum.elim m v (c y)

def Fits [Fintype E] (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (x : Bits E) (z : Bits (E ⊕ T)) (v : Bits V) :=
  Set.EqOn (phys E T z) x I ∧ Checks X a c x (marks E T z) v

def Stitched [Fintype E] (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (H : Relations.Rel E T) (x : Bits E) :=
  ∃ z ∈ H, ∃ v, Fits I X a c x z v

structure Seam [Fintype E] (U : Space E) (I : Set E) (X : Space E)
    (a c : Bits E → T ⊕ V) (B : Relations.Rel E T) : Prop where
  exterior : Pair.Supported X Iᶜ
  rows : ∀ x, x ∈ U ↔ Stitched I X a c B x
  extend : ∀ z ∈ B, ∀ v, ∃ x, Fits I X a c x z v

def FreeMap : Prop :=
  ∀ {E T : Type} [Fintype E] [Fintype T] (B : Relations.Rel E T),
    B.map (marks E T) = ⊤ → SimpleWords B →
    ∃ f : Bits E →ₗ[ZMod 2] Bits T, Pair.Mapping (insideWords B) f ∧
      dual (B.map (phys E T)) = insideWords B ⊓ LinearMap.ker f

def SeamCost : Prop :=
  ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V] {b : ℕ}
    (U W : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B H : Relations.Rel E T), Seam U I X a c B → H ≤ B →
    finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b →
    (∀ x, x ∈ W ↔ Stitched I X a c H x) → W ≤ U ∧ distance U W ≤ b

def SeamRelation : Prop :=
  ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V]
    (U : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B H : Relations.Rel E T) (p : T → T),
    Seam U I X a c B → H ≤ B → Keyed H p →
    ∃ L : Relations.Rel E (T ⊕ V),
      (∀ x, x ∈ L.map (phys E (T ⊕ V)) ↔ Stitched I X a c H x) ∧
      L.map (marks E (T ⊕ V)) = ⊤ ∧
      insideWords L = center (insideWords H) Iᶜ ⊔ X ∧ SimpleWords L

def PasteRepair : Prop :=
  ∀ {E T V : Type} [Fintype E] [Fintype T] [Fintype V] {b : ℕ}
    (U : Space E) (I : Set E) (X : Space E) (a c : Bits E → T ⊕ V)
    (B H : Relations.Rel E T) (p : T → T),
    Seam U I X a c B → H ≤ B → Keyed H p →
    finrank (ZMod 2) B ≤ finrank (ZMod 2) H + b →
    ∃ (W : Space E) (f : Bits E →ₗ[ZMod 2] Bits (T ⊕ V)),
      W ≤ U ∧ distance U W ≤ b ∧
      let A := center (insideWords H) Iᶜ ⊔ X
      dual W = A ⊓ LinearMap.ker f ∧ Pair.Mapping A f

end GroupOptimization.GeneralDeltaIP.Clique
