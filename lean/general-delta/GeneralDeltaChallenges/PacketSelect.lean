import GeneralDeltaChallenges.PacketFamily

/-! # Selecting a different return at every link -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

def count (m : ℕ) := 3 * (m+1) + 2

def Indices : Prop :=
  ∀ m k : ℕ, count m ≤ k → ∀ b : Bool, ∃ r : Fin (m+1) → Fin k,
    Injective r ∧ (∀ i, live (r i) m) ∧
      ∀ i : Fin m, if b then r i.succ < r i.castSucc else r i.castSucc < r i.succ

def Outer : Prop :=
  ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
    simple p → (∀ u, Family L p (X u) b) → along L p X →
    ∀ i j, brackets L (p 0) (fun u ↦ X u i 0) (fun u ↦ X u j (Fin.last m)) b

def picked (X : Fin t → Fin k → Fin (m+1) → C) (r : Fin (m+1) → Fin k) :=
  fun u i ↦ X u (r i) i

def Select : Prop :=
  ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
    simple p → compatible L → (∀ u, Family L p (X u) b) → along L p X →
    (∀ u, StrictMono (start L p (X u))) → count m ≤ k →
    ∃ q : Fin t → Fin (m+1) → C, clean q ∧ ∀ i : Fin (m+1),
      brackets L (p i.castSucc) (fun u ↦ q u i) (fun u ↦ q u ((finRotate (m+1)).symm i)) b

def NoSequence : Prop :=
  ∀ h m : ℕ, ∃ t : ℕ, ∀ {R C S T K : Type} [Fintype S] [Fintype T]
    {n k : ℕ} {A : Chart R C S T} (L : Plan A K n) (p : Fin (m+2) → K)
    (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
    valid A → Fintype.card S ≤ h → Fintype.card T ≤ h → tight L → compatible L →
    simple p → count m ≤ k → (∀ u, Family L p (X u) b) →
    (∀ u, StrictMono (start L p (X u))) → ¬ along L p X

end GroupOptimization.GeneralDeltaIP.Packet
