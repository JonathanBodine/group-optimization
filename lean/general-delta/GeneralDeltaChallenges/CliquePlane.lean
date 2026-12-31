import GeneralDeltaChallenges.CliqueScalar

/-! # A private plane through a prescribed elementary word -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def eraseWord (w : Bits E) : Bits E →ₗ[ZMod 2] Bits E where
  toFun x := (support w)ᶜ.indicator x
  map_add' x y := by funext i; by_cases hi : i ∈ support w <;> simp [hi]
  map_smul' a x := by funext i; by_cases hi : i ∈ support w <;> simp [hi]

def CrossesWord (X : Space E) (w z : Bits E) :=
  z ∈ X ∧ Pair.Elementary (X.map (eraseWord w)) (eraseWord w z) ∧
    (∃ i ∈ support w, z i = 1) ∧ (∃ i ∈ support w, z i = 0)

def GrowWord : Prop :=
  ∀ {E : Type} [Fintype E] (A : Space E) (S : Set E), Component A S →
    let X := center A Sᶜ
    ∀ w, Pair.Elementary X w → ∀ g : Bits E →ₗ[ZMod 2] ZMod 2,
      g w = 0 → (∃ z ∈ X, g z ≠ 0) → ∃ z, CrossesWord X w z ∧ g z ≠ 0

def WordPlane : Prop :=
  ∀ {E : Type} [Fintype E] (X : Space E) (w z : Bits E), Pair.Elementary X w →
    CrossesWord X w z →
    let Y := center X (support w ∪ support z)ᶜ
    finrank (ZMod 2) Y = 2 ∧ ∀ x ∈ Y, x ≠ 0 → Pair.Elementary X x

/-- A full section with no public kernel, containing the prescribed word.
Every contact reading on that section is an actual label. -/
structure PublicSection (X : Space E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (w : Bits E) (D : Set E) : Prop where
  kept : w ∈ center X Dᶜ
  equal : (center X Dᶜ).map f = X.map f
  faithful : ∀ x ∈ center X Dᶜ, f x = 0 → x = 0
  slot : ∀ i ∈ contacts X f, ∃ e ∈ D, ∀ x ∈ center X Dᶜ, x e = f x i

def FindSection : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (A : Space E) (S : Set E), Component A S →
    let X := center A Sᶜ
    ∀ f : Bits E →ₗ[ZMod 2] Bits M, finrank (ZMod 2) (X.map f) ≤ 2 →
    ∀ w, Pair.Elementary X w → f w ≠ 0 → ∃ D ⊆ S, PublicSection X f w D

end GroupOptimization.GeneralDeltaIP.Clique
