import GeneralDeltaChallenges.PacketTurns
import GeneralDeltaChallenges.TrackPlan

/-! # Bracketing two contacts at one track occurrence -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def directs [LinearOrder P] (f : P → ℤ) := StrictMono f ∨ StrictAnti f

def before (b : Bool) (x y : ℤ) := if b then x < y else y < x

def betweenCopies (x y : Fin t → ℤ) :=
  ∀ i j, i < j → max (x i) (y i) < min (x j) (y j)

def brackets (L : Plan A K n) (a : K) (x y : Fin t → C) (b : Bool) :=
  (∀ i, contacts L a (x i) ∧ contacts L a (y i)) ∧
  ∃ f : Fin (n+1) → ℤ, directs f ∧
    betweenCopies (f ∘ L.gap a ∘ x) (f ∘ L.gap a ∘ y) ∧
    ∀ i, before b (f (L.gap a (x i))) (f (L.gap a (y i)))

def Bracket : Prop :=
  ∀ {R C S T K : Type} {n t : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (a : K) (x y : Fin t → C) (b : Bool), tight L → brackets L a x y b →
    ∃ p : Fin t → R, Injective p ∧ (∀ u, L.place (p u) = a) ∧
      flips A p x b ∧ flips A p y (!b)

def TurnSamples : Prop :=
  ∀ {R C S T K I : Type} {n t : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (a : I → K) (q : Fin t → I → C) (f : Equiv.Perm I) (b : Bool),
    tight L → Injective a → (∀ i, brackets L (a i) (fun u ↦ q u i)
      (fun u ↦ q u (f.symm i)) b) →
    ∃ p : Fin t → I → R, clean p ∧ turns A p q f b

end GroupOptimization.GeneralDeltaIP.Packet
