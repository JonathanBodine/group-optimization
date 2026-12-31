import GeneralDeltaChallenges.TrackAxes

/-! # A reversed pair creates alternating incidences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Track

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def stairs (A : Chart R C S T) (p : Fin n → Bool → R) (q : Fin n → C)
    (u : Fin n → Bool → ZMod 2) (e : Bool) :=
  ∀ i j a, A.entry (p i a) (q j) = if i < j ∨ (i = j ∧ a = e) then u i a else u i a + 1

def Steps : Prop :=
  ∀ {R C S T I P : Type} [LinearOrder P] {n : ℕ} (A : Chart R C S T) (p : I → R)
    (D : Set C) (x : I → P) (u : I → ZMod 2) (v : Fin n → Bool → I) (e : Bool),
    Axis A p D x u → Forward x v → (∀ i, x (v i e) < x (v i (!e))) →
    ∃ q : Fin n → C, Injective q ∧ Set.range q ⊆ D ∧
      stairs A (fun i a ↦ p (v i a)) q (fun i a ↦ u (v i a)) e

def Ladder : Prop :=
  ∀ {R C S T I P Q : Type} [LinearOrder P] [LinearOrder Q] {n : ℕ}
    (A : Chart R C S T) (p : I → R) (D E : Set C) (x : I → P) (y : I → Q)
    (u z : I → ZMod 2) (v : Fin n → Bool → I),
    Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z → reversal x y v →
    ∃ (l : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
      Injective (uncurry l) ∧ Injective (uncurry q) ∧ ∀ b, stairs A l (fun i ↦ q i b) (g b) b

def NoSquare : Prop :=
  ∀ {R C S T : Type} (A : Chart R C S T) (B : Band Bool Bool S T)
    (p : Fin 4 → Bool → R) (q : Fin 4 → Bool → C) (g : Bool → Fin 4 → Bool → ZMod 2),
    valid A → Injective (uncurry p) → Injective (uncurry q) →
    (∀ b, stairs A p (fun i ↦ q i b) (g b) b) → ¬ recurring A B p q

def NoLadder : Prop :=
  ∀ h : ℕ, ∃ n : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T)
    (p : Fin n → Bool → R) (q : Fin n → Bool → C) (g : Bool → Fin n → Bool → ZMod 2),
    valid A → Injective (uncurry p) → Injective (uncurry q) →
    ¬ (∀ b, stairs A p (fun i ↦ q i b) (g b) b)

def Align : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {R C S T I P Q : Type} [Fintype S] [Fintype T] [Fintype I]
    [LinearOrder P] [LinearOrder Q] [Fintype P] [Fintype Q],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T) (p : I → R)
    (D E : Set C) (x : I → P) (y : I → Q) (u z : I → ZMod 2),
    valid A → Injective p → Disjoint D E → Axis A p D x u → Axis A p E y z →
    ∃ H K, H.ncard + K.ncard ≤ k ∧ Cuts x y H K

end GroupOptimization.GeneralDeltaIP.Track
