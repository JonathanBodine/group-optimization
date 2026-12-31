import GeneralDeltaChallenges.CliqueFolded

/-! # Marks carried by the visible components -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Signed

variable {E M C : Type} {n s z k l : ℕ} {A U W : Space E} {tag : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {P Q : Set E} {Y R O : Set M} {B : Set (M ⊕ E)}
    {p : M → M} {r : Fin n → M} {q : Edge n → E} {β : Fin k}
    {X : Space E} {T : E → Set M} {t : E → E} {i j : E} {u v : M}
    {L : Fin n → Set (M ⊕ E)}

abbrev Hub {M : Type} (Y : Set M) (k : ℕ) := Bits Y × Bits (Fin k)

def hub (Y : Set M) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (x : Bits E) : Hub Y k :=
  (fun y ↦ f x y.val,g x)

def Single (R : Set M) (v : M) (z : Bits M) :=
  v ∈ R ∧ R.indicator z = Pi.single v 1

def Spoke (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M) (i : E) (h : Hub Y k) :=
  ∃ x, Pair.Elementary (privateSpace X t i) x ∧ hub Y f g x = h ∧ ∃ v, Single R v (f x)

def AllTraversals : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
    Visible X t f g R Y →
    ∀ i, ∀ u ∈ sees X t f R i, ∀ v ∈ sees X t f R i, u ≠ v →
      ∃ x, Pair.Elementary (privateSpace X t i) x ∧ f x = pair u v ∧ g x = 0

def MoveSpoke : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
    Visible X t f g R Y →
    ∀ i h, Spoke X t f g R Y i h →
      (sees X t f R i).ncard ≤ 2 ∧ (∑ y, h.1 y) = 1 ∧
      ∀ v ∈ sees X t f R i, ∃ x, Pair.Elementary (privateSpace X t i) x ∧
        hub Y f g x = h ∧ Single R v (f x)

def HubOnly : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] {k : ℕ}
    (X : Space E) (t : E → E) (f : Bits E →ₗ[ZMod 2] Bits M)
    (g : Bits E →ₗ[ZMod 2] Bits (Fin k)) (R Y : Set M),
    Visible X t f g R Y →
    ∀ i, (sees X t f R i).Nonempty → ∀ x, Pair.Elementary (privateSpace X t i) x →
    R.indicator (f x) = 0 →
    hub Y f g x = 0 ∨ ∃ a b, Spoke X t f g R Y i a ∧
      Spoke X t f g R Y i b ∧ hub Y f g x = a+b

end GroupOptimization.GeneralDeltaIP.Clique
