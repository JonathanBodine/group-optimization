import GeneralDeltaChallenges.PacketTransfer
import GeneralDeltaChallenges.TrackRefinement

/-! # Parallel returns on a fixed itinerary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

/-- With m intermediate occurrences there are m+1 links. The last track
is given separately to allow restriction to any contiguous subwalk. -/
def simple (p : Fin (m+2) → K) :=
  p 0 = p (Fin.last (m+1)) ∧ Injective (fun i : Fin (m+1) ↦ p i.castSucc)

def start (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  fun j ↦ L.gap (p 0) (x j 0)

def finish (L : Plan A K n) (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) :=
  fun j ↦ L.gap (p (Fin.last (m+1))) (x j (Fin.last m))

def crosses [LinearOrder P] (b : Bool) (x y : Fin k → P) :=
  ∀ i j, if b then x i < y j else y j < x i

structure Family (L : Plan A K n) (p : Fin (m+2) → K)
    (x : Fin k → Fin (m+1) → C) (b : Bool) : Prop where
  visit : ∀ i j, x j i ∈ shared L (p i.castSucc) (p i.succ)
  separate : ∀ i j, i ≠ j → ∀ s t, x i s ≠ x j t
  first : Injective (start L p x)
  last : Injective (finish L p x)
  cross : crosses b (start L p x) (finish L p x)
  spans : ∀ i : Fin m, spaced (fun j ↦ L.gap (p i.succ.castSucc) (x j i.castSucc))
    (fun j ↦ L.gap (p i.succ.castSucc) (x j i.succ))

def column (X : Fin t → Fin k → Fin (m+1) → C) (i : Fin (m+1)) :=
  fun u j ↦ X u j i

def along (L : Plan A K n) (p : Fin (m+2) → K)
    (X : Fin t → Fin k → Fin (m+1) → C) :=
  ∀ u v, u < v → ∀ i j,
    max (start L p (X u) i) (finish L p (X u) i) <
    min (start L p (X v) j) (finish L p (X v) j)

def Position : Prop :=
  ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
    compatible L → (∀ u, Family L p (X u) b) → along L p X →
    (∀ u, StrictMono (start L p (X u))) →
    ∀ i : Fin (m+1), ∃ f : Fin (n+1) → ℤ, directs f ∧
      sorted (measure L (p i.castSucc) f (column X i)) i.val

def Inner : Prop :=
  ∀ {R C S T K : Type} {n k t m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (X : Fin t → Fin k → Fin (m+1) → C) (b : Bool),
    compatible L → (∀ u, Family L p (X u) b) → along L p X →
    (∀ u, StrictMono (start L p (X u))) →
    ∀ (i : Fin m) (j l : Fin k), live j (i.val+1) → live l (i.val+1) →
    (if b then l < j else j < l) →
      brackets L (p i.succ.castSucc)
        (fun u ↦ X u l i.succ) (fun u ↦ X u j i.castSucc) b

end GroupOptimization.GeneralDeltaIP.Packet
