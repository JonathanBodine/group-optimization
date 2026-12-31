import GeneralDeltaChallenges.PacketFamily

/-! # Shortest paths in an incidence relation -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def touch (w : I → J → Prop) (x y : I) := ∃ c, w x c ∧ w y c

def chain (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J) :=
  ∀ i, w (p i.castSucc) (q i) ∧ w (p i.succ) (q i)

def straight (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J) :=
  Injective p ∧ Injective q ∧ ∀ i j, w (p i) (q j) ↔ i = j.castSucc ∨ i = j.succ

def levels (w : I → J → Prop) (p : Fin (d+1) → I) (f : I → ℕ) :=
  (∀ i, f (p i) = i.val) ∧ ∀ x y, touch w x y → f x ≤ f y + 1

def Distance : Prop :=
  ∀ {I J : Type} (w : I → J → Prop) (a b : I), Relation.ReflTransGen (touch w) a b →
    ∃ (d : ℕ) (p : Fin (d+1) → I) (q : Fin d → J) (f : I → ℕ),
      p 0 = a ∧ p (Fin.last d) = b ∧ chain w p q ∧ levels w p f

def Geodesic : Prop :=
  ∀ {I J : Type} {d : ℕ} (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J)
    (f : I → ℕ), chain w p q → levels w p f → straight w p q

def Shortest : Prop :=
  ∀ {I J : Type} (w : I → J → Prop) (a b : I), Relation.ReflTransGen (touch w) a b →
    ∃ (d : ℕ) (p : Fin (d+1) → I) (q : Fin d → J),
      p 0 = a ∧ p (Fin.last d) = b ∧ straight w p q

def Reach : Prop :=
  ∀ {I J : Type} {d : ℕ} (w : I → J → Prop) (p : Fin (d+1) → I) (q : Fin d → J),
    chain w p q → Relation.ReflTransGen (touch w) (p 0) (p (Fin.last d))

end GroupOptimization.GeneralDeltaIP.Jump
