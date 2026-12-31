import GeneralDeltaChallenges.ReachCode
import GeneralDeltaChallenges.BinaryCode

/-! # Choosing between two options with unary and pair restrictions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TwoChoice

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Stable
open scoped Classical

variable {n m : ℕ} {H : Node (Fin n) → Node (Fin n) → Prop}
    {x y : Node (Fin n)} {u : Fin n → Bool}

def opposite (x : Node (Fin n)) := (x.1,!x.2)

def avoids (H : Node (Fin n) → Node (Fin n) → Prop) (u : Fin n → Bool) :=
  ∀ i j, ¬ H (i,u i) (j,u j)

def arrows (H : Node (Fin n) → Node (Fin n) → Prop) :
    Finset (Node (Fin n) × Node (Fin n)) :=
  {p | H p.1 (opposite p.2) ∨ H (opposite p.2) p.1}

def literals (n : ℕ) := (Numbering.fin n).node

def past (H : Node (Fin n) → Node (Fin n) → Prop) (x : Node (Fin n)) :
    Finset (Fin (literals n).n) :=
  {i | CanReach (arrows H) ((literals n).e i) x}

def wins (A B : Finset (Fin m)) :=
  ∃ i ∈ A, i ∉ B ∧ ∀ j ∈ B, j < i → j ∈ A

def pick (H : Node (Fin n) → Node (Fin n) → Prop) (i : Fin n) :=
  decide (wins (past H (i,true)) (past H (i,false)))

def Correct : Prop :=
  ∀ {n : ℕ} (H : Node (Fin n) → Node (Fin n) → Prop),
    (∃ u, avoids H u) ↔ avoids H (pick H)

def bits (u : Fin n → Bool) := Value.vec n fun i ↦ .bit (u i)

def table (H : Node (Fin n) → Node (Fin n) → Prop) (a b : Bool) :=
  Value.vec n fun i ↦ .vec n fun j ↦ .bit (decide (H (i,a) (j,b)))

def ArrowsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop},
    (∀ a b, SP E (fun i ↦ table (H i) a b)) →
    SP E (fun i ↦ (literals (n i)).edges (arrows (H i)))

def WinsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ}
    {A B : ∀ i, Finset (Fin (m i))},
    SP E (fun i ↦ .mask (A i)) → SP E (fun i ↦ .mask (B i)) →
    SP E (fun i ↦ .bit (decide (wins (A i) (B i))))

def Program : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {H : ∀ i, Node (Fin (n i)) → Node (Fin (n i)) → Prop},
    (∀ a b, SP E (fun i ↦ table (H i) a b)) →
    SP E (fun i ↦ bits (pick (H i))) ∧ SP E (fun i ↦ .bit (decide (∃ u, avoids (H i) u)))

end GroupOptimization.GeneralDeltaIP.TwoChoice
