import GeneralDeltaChallenges.PacketSegment

/-! # Projecting a surviving packet to an earlier stage -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def Project : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
    Family M p x b → Family L (g ∘ p) x b

def Survive : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
    simple p → Family M p x b →
    ¬blocked (H (g (p 0))) (start L (g ∘ p) x) (finish L (g ∘ p) x)

def Collapse : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n m k : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    ∀ (p : Fin (m+2) → J) (x : Fin k → Fin (m+1) → C) (b : Bool),
    simple p → Family M p x b → ¬simple (g ∘ p) →
    ∃ r < m, ∃ (a : Fin (r+2) → K) (y : Fin k → Fin (r+1) → C) (e : Bool),
      simple a ∧ Family L a y e

end GroupOptimization.GeneralDeltaIP.Packet
