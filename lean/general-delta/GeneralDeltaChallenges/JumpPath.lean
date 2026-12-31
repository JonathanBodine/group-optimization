import GeneralDeltaChallenges.JumpDistance

/-! # Extracting a repeated jump path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Jump

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Track Packet

variable {I J K L R C S T E F P Q : Type} {A : Chart R C S T}
    {a b k m n r s t h d l : ℕ}

def arc (B : Band I J S T) (i : I) (j : J) := B.upper i j ≠ B.lower i j

def path (B : Band (Fin (d+1)) (Fin d) S T) :=
  ∀ i j, arc B i j ↔ i = j.castSucc ∨ i = j.succ

def contains (A : Chart R C S T) (d t : ℕ) :=
  ∃ (p : Fin t → Fin (d+1) → R) (q : Fin t → Fin d → C) (B : Band (Fin (d+1)) (Fin d) S T),
    Injective (uncurry p) ∧ Injective (uncurry q) ∧ recurring A B p q ∧ path B

def Prefix : Prop :=
  ∀ {R C S T I J : Type} {k d t l : ℕ} (A : Chart R C S T) (B : Band I J S T)
    (p : Fin k → I → R) (q : Fin k → J → C), Injective (uncurry p) → Injective (uncurry q) →
    recurring A B p q → ∀ (u : Fin (l+1) → I) (v : Fin l → J), straight (arc B) u v →
    d ≤ l → t ≤ k → contains A d t

def Extraction : Prop :=
  ∀ h d t : ℕ, 2 ≤ d → ∃ w : ℕ, ∀ {R C S T : Type}
    [Fintype R] [Fintype C] [Fintype S] [Fintype T] (A : Chart R C S T),
    Fintype.card S ≤ h → Fintype.card T ≤ h → valid A → w < linearWidth (normalized A) →
    contains A d t

end GroupOptimization.GeneralDeltaIP.Jump
