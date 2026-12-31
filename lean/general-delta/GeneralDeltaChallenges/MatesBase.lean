import GeneralDeltaChallenges.SignalRouting

/-! # Matchings of path terminals -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

structure Matching (n : ℕ) where
  mate : Label n → Label n
  twice : Involutive mate
  diff : ∀ i, mate i ≠ i

def index (i : Label n) := if i.2 then n+1+i.1.val else i.1.val

def primary (M : Matching n) (i : Label n) := index i < index (M.mate i)

abbrev First (M : Matching n) := {i // primary M i}

def adjacent (i j : Label n) :=
  i.2 = j.2 ∧ (i.1.val + 1 = j.1.val ∨ j.1.val + 1 = i.1.val)

def breaks (M : Matching n) : Set (Fin n × Bool) :=
  {e | ¬adjacent (M.mate (e.1.castSucc,e.2)) (M.mate (e.1.succ,e.2))}

def discrepancies [Fintype T] (P : Road n S T) (M : Matching n) :=
  Set.range (fun x i ↦ ends P x 0 i + ends P x 0 (M.mate i))

def EndpointBound : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] (k : ℕ), ∃ r : ℕ,
    ∀ {n : ℕ} (P : Road n S T) (M : Matching n), path P → admissible P →
    (breaks M).ncard ≤ k → (discrepancies P M).ncard ≤ k → n ≤ r

def Coordinates : Prop :=
  ∀ {n : ℕ}, Injective (index (n := n)) ∧ (∀ i : Label n, index i < 2*(n+1)) ∧
    (∀ (i j : Fin (n+1)) (b : Bool), index (i,b) < index (j,b) ↔ i < j) ∧
    (∀ i j : Label n, adjacent i j → index i + 1 = index j ∨ index j + 1 = index i)

def FirstSide : Prop :=
  ∀ {n : ℕ} (M : Matching n), (∀ i, primary M (M.mate i) ↔ ¬primary M i) ∧
    Fintype.card (First M) = n+1

def home (M : Matching n) (i : Label n) := if primary M i then i else M.mate i

def Home : Prop :=
  ∀ {n : ℕ} (M : Matching n) (i : Label n),
    primary M (home M i) ∧ home M (M.mate i) = home M i ∧
    (home M i = i ↔ primary M i)

end GroupOptimization.GeneralDeltaIP.Mates
