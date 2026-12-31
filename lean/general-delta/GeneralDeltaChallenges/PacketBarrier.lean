import GeneralDeltaChallenges.PacketSelect

/-! # Hitting the hull of every packet with a fixed itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def EndpointHits : Prop :=
  ∀ {P : Type} [LinearOrder P] [Fintype P] (D : Set (P × P)) (t : ℕ),
    (∀ p ∈ D, p.1 ≤ p.2) →
    (¬ ∃ e : Fin t → P × P, (∀ i, e i ∈ D) ∧ ∀ i j, i < j → (e i).2 < (e j).1) →
    ∃ H : Set P, H.ncard ≤ t ∧ ∀ p ∈ D, ∃ x ∈ H, p.1 ≤ x ∧ x ≤ p.2

def blocked [LinearOrder P] (H : Set P) (x y : Fin k → P) :=
  ∃ c ∈ H, (∃ i, min (x i) (y i) ≤ c) ∧ (∃ j, c ≤ max (x j) (y j))

def Reindex : Prop :=
  ∀ {R C S T K : Type} {n k m s : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool),
    Family L p x b → s ≤ k → ∃ e : Fin s → Fin k,
    Injective e ∧ Family L p (x ∘ e) b ∧ StrictMono (start L p (x ∘ e))

def Barrier : Prop :=
  ∀ h m : ℕ, ∃ r : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
    {n : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K),
    valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
    simple p → ∃ H : Set (Fin (n+1)), H.ncard ≤ r ∧
      ∀ {k : ℕ} (x : Fin k → Fin (m+1) → C) (b : Bool),
        Family L p x b → count m ≤ k → blocked H (start L p x) (finish L p x)

end GroupOptimization.GeneralDeltaIP.Packet
