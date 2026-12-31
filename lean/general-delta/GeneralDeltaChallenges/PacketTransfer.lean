import GeneralDeltaChallenges.PacketTrim

/-! # Transporting ordered departures to the next track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def measure (L : Plan A K n) (a : K) (f : Fin (n+1) → ℤ)
    (x : Fin t → Fin k → C) := fun i j ↦ f (L.gap a (x i j))

def OrientLink : Prop :=
  ∀ {R C S T K : Type} {n : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (a b : K) (f : Fin (n+1) → ℤ), compatible L → directs f →
    ∃ g : Fin (n+1) → ℤ, directs g ∧ together (f ∘ L.gap a) (g ∘ L.gap b) (shared L a b)

def Transfer : Prop :=
  ∀ {R C S T K : Type} {n t k : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (a b : K) (f : Fin (n+1) → ℤ) (x y : Fin t → Fin k → C) (d : ℕ),
    compatible L → directs f → sorted (measure L a f x) d →
    (∀ i j, x i j ∈ shared L a b) →
    (∀ i, spaced (L.gap b ∘ x i) (L.gap b ∘ y i)) →
    ∃ g : Fin (n+1) → ℤ, directs g ∧ delivered (measure L b g x) (measure L b g y) d

def ReadBrackets : Prop :=
  ∀ {R C S T K : Type} {n t k : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (a : K) (f : Fin (n+1) → ℤ) (x y : Fin t → Fin k → C) (d : ℕ),
    directs f → delivered (measure L a f x) (measure L a f y) d →
    (∀ i j, contacts L a (x i j) ∧ contacts L a (y i j)) →
    ∀ (i j : Fin k) (b : Bool), live i (d+1) → live j (d+1) → (if b then j < i else i < j) →
      brackets L a (fun u ↦ y u j) (fun u ↦ x u i) b

end GroupOptimization.GeneralDeltaIP.Packet
