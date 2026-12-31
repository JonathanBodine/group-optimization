import GeneralDeltaChallenges.PacketProject

/-! # Cutting all itineraries in stages -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def restrained (L : Plan A K n) (s : ℕ) :=
  ∀ {m k : ℕ}, m < s → ∀ (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
    simple p → Family L p x b → k < count m

def shield (L : Plan A K n) (s : ℕ) (H : K → Set (Fin (n+1))) :=
  ∀ (p : Fin (s+2) → K), simple p → ∀ {k : ℕ} (x : Fin k → Fin (s+1) → C) (b : Bool),
    Family L p x b → count s ≤ k → blocked (H (p 0)) (start L p x) (finish L p x)

def Simultaneous : Prop :=
  ∀ h s : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T] [Fintype K]
    {n : ℕ} {A : Chart R C S T} (L : Plan A K n),
    valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
    ∃ H : K → Set (Fin (n+1)), (∀ a, (H a).ncard ≤ Fintype.card K ^ (s+2) * r) ∧ shield L s H

def Advance : Prop :=
  ∀ {R C S T K J : Type} {A : Chart R C S T} {n s : ℕ} (L : Plan A K n)
    (M : Plan A J n) (g : J → K) (H : K → Set (Fin (n+1))), Refines L M g H →
    restrained L s → shield L s H → restrained M (s+1)

def Stages : Prop :=
  ∀ h s : ℕ, ∃ k : ℕ, ∀ {R C S T : Type} [Fintype S] [Fintype T] [Fintype R] [Fintype C],
    Fintype.card S ≤ h → Fintype.card T ≤ h → ∀ (A : Chart R C S T), valid A →
    ∃ (K : Type) (_ : Fintype K) (n : ℕ) (L : Plan A K n),
      Fintype.card K ≤ k ∧ tight L ∧ compatible L ∧ restrained L s

end GroupOptimization.GeneralDeltaIP.Packet
