import GeneralDeltaChallenges.PacketSample

/-! # An alternating cycle in a sequence of samples -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def flips (A : Chart R C S T) (p : Fin n → R) (q : Fin n → C) (b : Bool) :=
  ∀ i j, (if b then i < j else j < i) → A.entry (p i) (q j) ≠ A.entry (p j) (q j)

def turns (A : Chart R C S T) (p : Fin n → I → R) (q : Fin n → I → C)
    (f : I → I) (b : Bool) :=
  ∀ i, flips A (fun u ↦ p u i) (fun u ↦ q u i) b ∧
    flips A (fun u ↦ p u (f i)) (fun u ↦ q u i) (!b)

def Direction : Prop :=
  ∀ {R C S T I J : Type} {t : ℕ} (A : Chart R C S T) (B : Band I J S T)
    (p : Fin t → I → R) (q : Fin t → J → C), 2 ≤ t → recurring A B p q →
    ∀ i j b, flips A (fun u ↦ p u i) (fun u ↦ q u j) b →
      (if b then rise B i j else fall B i j) = 1

def NoTurns : Prop :=
  ∀ {I : Type} [Fintype I] [Nonempty I] (h : ℕ), ∃ n : ℕ,
    ∀ {R C S T : Type} [Fintype S] [Fintype T], Fintype.card S ≤ h → Fintype.card T ≤ h →
    ∀ (A : Chart R C S T) (p : Fin n → I → R) (q : Fin n → I → C) (f : I → I) (b : Bool),
    valid A → clean p → clean q → ¬ turns A p q f b

end GroupOptimization.GeneralDeltaIP.Packet
