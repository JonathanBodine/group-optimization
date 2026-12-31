import GeneralDeltaChallenges.BrickSubdivide
import GeneralDeltaChallenges.TrackWall

/-! # Coordinates of brick boundaries on the trimmed wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Brick

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block

variable {E I J V C : Type} {U : Space E} {X Y S : Set E} {m n k d w : ℕ}
    {p : I → Set E} {b : Fin m × Fin n → Set E}

open Subdivision Tracks Wall

variable {r : ℕ}

abbrev Tile (r : ℕ) := Fin (r-1) × Fin (r-1)

def shade (j : Tile r) : Fin 2 × Fin 2 :=
  (⟨j.1.val % 2, by omega⟩, ⟨j.2.val % 2, by omega⟩)

def x (j : Tile r) := 2 * j.2.val + 2 - j.1.val % 2
def y (j : Tile r) := j.1.val + 1

def dx (i : Fin 6) : ℕ := if i.val ≤ 2 then i.val else 5-i.val
def dy (i : Fin 6) : ℕ := if i.val ≤ 2 then 0 else 1

def start (i : Fin 6) := if i.val ≤ 2 then i else i+1
def finish (i : Fin 6) := if i.val ≤ 2 then i+1 else i

def Placed (v : Tile r → Fin 6 → Site r) :=
  ∀ j i, col (v j i) = x j + dx i ∧ row (v j i) = y j + dy i

def Drawn (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r) :=
  ∀ j i, lo r (e j i) = v j (start i) ∧ hi r (e j i) = v j (finish i)

def Place : Prop :=
  ∀ r, ∃ (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    Placed v ∧ Drawn v e

def Unique : Prop :=
  ∀ r (e f : Link r), lo r e = lo r f → hi r e = hi r f → e = f

def Colour : Prop :=
  ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    Placed v → Drawn v e → Hexagons (lo r) (hi r) e v shade

def Meet : Prop :=
  ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    Placed v → Drawn v e → ArrayOn (fun j ↦ Set.range (e j))

def Cover : Prop :=
  ∀ r, 2 ≤ r → ∀ (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    Placed v → Drawn v e → ∀ l, ∃ j, l ∈ Set.range (e j)

def Many : Prop :=
  ∀ r (v : Tile r → Fin 6 → Site r) (e : Tile r → Fin 6 → Link r),
    Placed v → Drawn v e → (r-1)*(r-1) ≤ Nat.card (Link r)

end GroupOptimization.GeneralDeltaIP.Brick
