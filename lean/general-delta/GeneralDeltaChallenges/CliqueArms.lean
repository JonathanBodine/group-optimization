import GeneralDeltaChallenges.CliqueForest
import GeneralDeltaChallenges.SignedThin

/-! # Replacing each star by links through a single contact -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {M C E : Type} {n k l : ℕ} {T : C → Set M} {R : C → M → ZMod 2 → Prop}
    {r : C → M} {w : C → Bits M} {G H : Net (M ⊕ C)} {p : Bits (M ⊕ C)}
    {B : Node n → Set (M ⊕ C)}

def arms (T : C → Set M) (R : C → M → ZMod 2 → Prop) : Net (M ⊕ C) where
  adj
    | .inl x, .inr i, a => x ∈ T i ∧ R i x a
    | .inr i, .inl x, a => x ∈ T i ∧ R i x a
    | _, _, _ => False
  symm := by rintro (x|i) (y|j) b h <;> exact h
  ne := by rintro (x|i) (y|j) b h <;> first | exact False.elim h | simp

def Wire.bit (w : C → Bits M) (z : Wire T r) := w z.val.1 z.source + w z.val.1 z.target

def RootChoice (T : C → Set M) (r : C → M) :=
  ∀ i, (T i).Nonempty → r i ∈ T i

def Allowed (T : C → Set M) (R : C → M → ZMod 2 → Prop) (w : C → Bits M) :=
  ∀ i, ∀ x ∈ T i, R i x (w i x)

/-- A selected bit on every arm agrees with the prescribed signed edges
in the model, after undoing its switch. -/
structure ArmData (T : C → Set M) (H : Net (M ⊕ C)) (p : Bits (M ⊕ C))
    (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (r : C → M) : Prop where
  roots : RootChoice T r
  ordinary : ∀ j, ∃ x, Sum.inl x ∈ B j
  internal : ∀ j i, Sum.inr i ∈ B j → Sum.inl (r i) ∈ B j ∧ H.adj (.inr i) (.inl (r i)) 0
  edge : ∀ ⦃x y a⦄, H.adj x y a → ∃ v i,
    ((x = .inl v ∧ y = .inr i) ∨ (y = .inl v ∧ x = .inr i)) ∧
      v ∈ T i ∧ w i v = p (.inr i) + a + p (.inl v)

def ChooseArms : Prop :=
  ∀ {M C : Type} [Nonempty M] {n : ℕ} (T : C → Set M) (R : C → M → ZMod 2 → Prop),
    (∀ i, ∀ x ∈ T i, ∃ a, R i x a) →
    ∀ (p : Bits (M ⊕ C)) (H : Net (M ⊕ C)) (B : Node n → Set (M ⊕ C)),
    H.Sub ((arms T R).shift p) → SimpleExtra H B →
    ∃ w r, Allowed T R w ∧ ArmData T H p B w r

def ArmPattern : Prop :=
  ∀ {M C : Type} {n : ℕ} (T : C → Set M) (H : Net (M ⊕ C)) (p : Bits (M ⊕ C))
    (B : Node n → Set (M ⊕ C)) (w : C → Bits M) (r : C → M),
    SimpleExtra H B → ArmData T H p B w r →
    ∃ J q, Pattern (Wire.source (T := T) (r := r)) Wire.target (Wire.bit w)
      (fun j ↦ Sum.inl ⁻¹' B j) J q (p ∘ Sum.inl)

def ExtraPattern : Prop :=
  ∀ {M C : Type} [Nonempty M] (T : C → Set M) (R : C → M → ZMod 2 → Prop) (n : ℕ),
    (∀ i, ∀ x ∈ T i, ∃ a, R i x a) → Extra (arms T R) (n+n) →
    ∃ w r, Allowed T R w ∧ RootChoice T r ∧ ∃ (D : Node n → Set M), ∃ J q p,
      Pattern (Wire.source (T := T) (r := r)) Wire.target (Wire.bit w) D J q p

end GroupOptimization.GeneralDeltaIP.Clique
