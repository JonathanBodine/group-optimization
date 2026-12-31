import GeneralDeltaChallenges.PacketBarrier

/-! # Subwalks and repetitions after projecting to a coarser plan -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packet

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h : ℕ}

structure Segment (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)) : Prop where
  left : ∀ l, i l.castSucc = (j l).castSucc
  right : ∀ l, i l.succ = (j l).succ

def Shorter : Prop :=
  ∀ {K J : Type} {m : ℕ} (g : J → K) (p : Fin (m+2) → J), simple p → ¬simple (g ∘ p) →
    ∃ r < m, ∃ (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)),
      Segment i j ∧ p (i 0) ≠ p (i (Fin.last (r+1))) ∧ simple (g ∘ p ∘ i)

def Ends : Prop :=
  ∀ {R C S T K : Type} {n k m : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool), Family L p x b →
    ∀ i : Fin (m+1), Injective (fun u ↦ L.gap (p i.castSucc) (x u i)) ∧
      Injective (fun u ↦ L.gap (p i.succ) (x u i))

def Restrict : Prop :=
  ∀ {R C S T K : Type} {n k m r : ℕ} {A : Chart R C S T} (L : Plan A K n)
    (p : Fin (m+2) → K) (x : Fin k → Fin (m+1) → C) (b : Bool), Family L p x b →
    ∀ (i : Fin (r+2) → Fin (m+2)) (j : Fin (r+1) → Fin (m+1)), Segment i j →
    ∀ e : Bool, crosses e (start L (p ∘ i) (fun u ↦ x u ∘ j))
      (finish L (p ∘ i) (fun u ↦ x u ∘ j)) → Family L (p ∘ i) (fun u ↦ x u ∘ j) e

end GroupOptimization.GeneralDeltaIP.Packet
