import GeneralDeltaChallenges.SwitchReady

/-! # Connected cells in a rectangular array -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Tracks

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open BoxGrid Subdivision Switch

variable {E V W R J I : Type} {a z : E → V} {X Y : V → ℕ}
    {m n p k h d s t : ℕ} {f : ℕ → ℕ → ℕ} {u v : R → ℕ}

def cell (X Y : V → ℕ) (i j : ℕ) := {v | X v = i ∧ Y v = j}

structure Mesh (a z : E → V) (m n : ℕ) (X Y : V → ℕ) : Prop where
  bound : ∀ v, X v ≤ m ∧ Y v ≤ n
  full : ∀ i ≤ m, ∀ j ≤ n, (cell X Y i j).Nonempty
  tied : ∀ i ≤ m, ∀ j ≤ n, Tied a z (cell X Y i j)
  across : ∀ i < m, ∀ j ≤ n, Bridge a z (cell X Y i j) (cell X Y (i+1) j)
  along : ∀ i ≤ m, ∀ j < n, Bridge a z (cell X Y i j) (cell X Y i (j+1))

/-- A selection of a nonempty interval for each output position in each row.
At a fixed position, intervals in consecutive rows have a common column. -/
structure Bands (m n p : ℕ) (f : ℕ → ℕ → ℕ) : Prop where
  mono : ∀ x ≤ m, ∀ x' ≤ m, ∀ y ≤ n, x ≤ x' → f x y ≤ f x' y
  bound : ∀ x ≤ m, ∀ y ≤ n, f x y ≤ p
  full : ∀ i ≤ p, ∀ y ≤ n, ∃ x ≤ m, f x y = i
  join : ∀ i ≤ p, ∀ y < n, ∃ x ≤ m, f x y = i ∧ f x (y+1) = i

def Reverse : Prop :=
  ∀ {V E : Type} (a z : E → V) (m n : ℕ) (X Y : V → ℕ),
    Mesh a z m n X Y → Mesh a z n m Y X

def Coarsen : Prop :=
  ∀ {V E : Type} (a z : E → V) (m n p : ℕ) (X Y : V → ℕ) (f : ℕ → ℕ → ℕ),
    Mesh a z m n X Y → Bands m n p f →
      Mesh a z p n (fun v ↦ f (X v) (Y v)) Y

def bridgeTo [Fintype J] (i j : ℕ) : Option J :=
  if h : j ≠ 0 ∧ i%2 = 1 ∧ i/2 < Fintype.card J then
    some ((Fintype.equivFin J).symm ⟨i/2,h.2.2⟩)
  else none

def lane [Fintype J] (j : J) := 2 * ((Fintype.equivFin J) j).val + 1

def Teeth : Prop :=
  ∀ {V E J : Type} [Fintype J] (a z : E → V) (n : ℕ) (X Y : V → ℕ),
    Mesh a z (2 * Fintype.card J) n X Y → 0 < n →
    Star a z (fun v ↦ bridgeTo (J := J) (X v) (Y v)) ∧
    ∀ (l : J) (j : ℕ), 0 < j → bridgeTo (lane l) j = some l ∧
      bridgeTo (J := J) (lane l + 1) j = none

end GroupOptimization.GeneralDeltaIP.Tracks
