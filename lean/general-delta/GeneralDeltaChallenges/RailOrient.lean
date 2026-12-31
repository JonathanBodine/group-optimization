import GeneralDeltaChallenges.RailOrder

/-! # Choosing the direction and ordering the three positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RailOrder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair CyclicTest SquareTest Records Rails RailPlan

variable {I J K X Y E M F R C S T W : Type}
    {d h k m n p r s t l b : ℕ}

def reverse (v : Fin m → R → Rim n) (rev : Bool) := v ∘ transform rev

def Reverse : Prop :=
  ∀ {R : Type} {n m : ℕ} (v : Fin m → R → Rim n), 3 ≤ m → Orderly v → ∀ rev,
    Orderly (reverse v rev) ∧ together (reverse v rev) = together v ∧
      ∀ a, forward (reverse v rev) a = if rev then !(forward v a) else forward v a

def Oriented (dir : Bool) (v : Fin (p*4) → R → Rim n) (f : Fin 3 → Spot R) :=
  ∀ i, ∀ j k, j < k → before dir (group v i (f j)) (group v i (f k))

def SortThree : Prop :=
  ∀ {n : ℕ} (f : Fin 3 → Rim n), Injective f → ∀ dir, ∃ e : Equiv.Perm (Fin 3),
    ∀ j k, j < k → before dir (f (e j)) (f (e k))

def Propagate : Prop :=
  ∀ {R : Type} {n p : ℕ} (v : Fin (p*4) → R → Rim n), Orderly v →
    ∀ (i : Fin p) (f : Fin 3 → Spot R) (dir : Bool),
    (∀ j k, j < k → before dir (group v i (f j)) (group v i (f k))) →
    Oriented dir v f

def orient (dir : Bool) (i : Fin 3) := if dir then i else i.rev

def primary {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (a : Fin 3) (u : Upper k)
    (e : Equiv.Perm (Fin 3)) :=
  Located (together q.first.col) u a ∧ Solves Laminar.triple (firstTail q) u colors ∧
    Oriented (forward q.first.col a) q.first.col (u.target ∘ e)

def secondary {P : J → Bits (Rim n)} (q : Pattern P h (p*4)) (dir rev : Bool) (a : Arm)
    (u : Lower k) :=
  let v := sampleCol q rev
  Orderly v ∧ forward v a = dir ∧ Located (together v) u a ∧
    Solves (fun _ ↦ q.diag - eraser q rev) (fun _ ↦ q.low - q.high) u stripe ∧
    Oriented dir v (u.target ∘ orient dir)

def Primary : Prop :=
  ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)),
    0 < p → ∃ k a, ∃ u : Upper k, ∃ e, primary q a u e

def Secondary : Prop :=
  ∀ {J : Type} {n h p : ℕ} {P : J → Bits (Rim n)} (q : Pattern P h (p*4)),
    0 < p → ∀ dir, ∃ k rev a, ∃ u : Lower k, secondary q dir rev a u

end GroupOptimization.GeneralDeltaIP.RailOrder
