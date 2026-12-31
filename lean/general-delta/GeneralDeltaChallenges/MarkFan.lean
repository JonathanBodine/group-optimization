import GeneralDeltaChallenges.MarkHub
import GeneralDeltaChallenges.MarkOuter
import GeneralDeltaChallenges.MarkOrder

/-! # Marked triples with ordered arms on a path and a possible common hub -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {s : ℕ}

def off (e : C → Fin 3 → ι) (q : Fin s → C) : Set ι :=
  {x | ∀ i j, x ≠ e (q i) j}

/-- The sentinel m represents the off-path hub and occurs only in
the third slot of a two-exit piece. -/
structure Positions (s d m : ℕ) (f : Fin s → Fin 3 → ℕ) : Prop where
  degree : d = 2 ∨ d = 3
  sorted : ∀ i, StrictMono (f i)
  onLine : ∀ i j, j.val < d → f i j < m
  hub : ∀ i j, d ≤ j.val → f i j = m
  unique : ∀ i j k l, f i j < m → f i j = f k l → (i, j) = (k, l)

structure Fan (G : Ends ι V) (e : C → Fin 3 → ι) (a : C → Fin 3 → V)
    (s d m : ℕ) (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3))
    (l : Fin m → V) (W : Set V) (K : Fin s → Fin 3 → Set V)
    (f : Fin s → Fin 3 → ℕ) : Prop where
  inj : Injective q
  pos : Positions s d m f
  line : Line G (off e q) l
  small : W.Subsingleton
  away : Disjoint W (Set.range l)
  joined : ∀ i j, Joined G (off e q) (K i j)
  corner : ∀ i j, a (q i) (π i j) ∈ K i j
  free : ∀ i j, Disjoint (K i j) (Set.range l)
  sep : ∀ i j k h, (i,j) ≠ (k,h) → K i j ∩ K k h ⊆ W
  clear : ∀ i j, j.val < d → Disjoint (K i j) W
  common : ∀ i j, d ≤ j.val → W.Nonempty ∧ W ⊆ K i j
  endEdge : ∀ i j (h : j.val < d), ∃ v ∈ K i j,
    Near G (off e q) v (l ⟨f i j, pos.onLine i j h⟩)

def FindFan : Prop :=
  ∀ s : ℕ, 3 ≤ s → ∃ N : ℕ, ∀ {ι C V : Type} [Fintype ι] [Fintype C] [Fintype V]
    (G : Ends ι V) (cog : Bool) (e : C → Fin 3 → ι) (a : C → Fin 3 → V),
    N ≤ Fintype.card C → Network G cog e a →
    ∃ (d m : ℕ) (q : Fin s → C) (π : Fin s → Equiv.Perm (Fin 3))
      (l : Fin m → V) (W : Set V) (K : Fin s → Fin 3 → Set V) (f : Fin s → Fin 3 → ℕ),
        Fan G e a s d m q π l W K f

end GroupOptimization.GeneralDeltaIP.Mark
