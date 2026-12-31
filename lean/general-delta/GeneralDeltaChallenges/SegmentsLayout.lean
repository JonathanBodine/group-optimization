import GeneralDeltaChallenges.PairDualReading
import GeneralDeltaChallenges.TrackAgreement

/-! # Two readings of each site as one segment of an ordered track -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def switches (p : Fin (n+1) → Fin k) (v : Label n → ℕ) (a : Fin k) (x : ℕ) :=
  (∃ i : Label n, p i.1 = a ∧ v i < x) ∧ ∃ i : Label n, p i.1 = a ∧ x ≤ v i

def separate (v : Label n → ℕ) (i j : Fin (n+1)) :=
  (∀ b c, v (i,b) < v (j,c)) ∨ ∀ b c, v (j,b) < v (i,c)

structure Layout (P : Road n S T) (k : ℕ) where
  place : Fin (n+1) → Fin k
  pos : Label n → ℕ
  gap : Fin k → Fin n → ℕ
  base : Fin k → Fin n → ZMod 2
  distinct : ∀ i, pos (i,false) ≠ pos (i,true)
  disjoint : ∀ i j, i ≠ j → place i = place j → separate pos i j
  read : ∀ i j, row P i j = base (place i.1) j ↔ pos i < gap (place i.1) j
  agree : ∀ a b, aligned (gap a) (gap b)
    {j | switches place pos a (gap a j) ∧ switches place pos b (gap b j)}

def Layouts : Prop :=
  ∀ h : ℕ, ∃ k : ℕ, ∀ {n : ℕ} (P : Road n (Fin h) (Fin h)),
    path P → admissible P → Nonempty (Layout P k)

end GroupOptimization.GeneralDeltaIP.Segments
