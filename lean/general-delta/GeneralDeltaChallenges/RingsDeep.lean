import GeneralDeltaChallenges.RingsTails

/-! # The annular data beyond a strip -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def seams (a b : E → V) (H : Set E) (f : V → ℕ) (n j : ℕ) :=
  {S | ∃ i, n ≤ i ∧ i < j ∧ S = belt a b H f i}

structure Deep [Fintype E] (a b : E → V) (H : Set E) (f : V → ℕ)
    (u : Fin (d+1) → V) (p : Fin (m+1) → V) (n l : ℕ) : Prop where
  graded : Graded a b H f
  inj : Injective u
  rim : ∀ i, f (u i) = 0
  bottom : ∀ i, 2*l < f (p i)
  annular : Surface.Band a b H u p ∅
  rings : ∀ i, n ≤ i → i ≤ l → Tied a b H (ring f i)
  caps : ∀ j, n ≤ j → j ≤ l →
    ∃ (k : ℕ) (y : Fin (k+1) → V), Set.range y = ring f j ∧
      Surface.Band a b (outerEdges a b H f j) u y (seams a b H f n j)

def pad (w t : ℕ) := (w+3)*(t+2)

def depth (n w t : ℕ) := n + span w (pad w t)

def AtBarrier (a b : E → V) (H : Set E) (f : V → ℕ) (u : Fin (d+1) → V)
    (D K : Set V) (i j : ℕ) :=
  Barrier (sub a H) (sub b H) (Set.range u) (ring f j) D K ∧
    (∀ x ∈ D, f x < 2*i) ∧ (∀ x ∈ K, f x ≤ 2*i) ∧
    (∃ g, Connects (sub a H) (sub b H) D K (Set.range u) g) ∧
    (∃ g, Connects (sub a H) (sub b H) (D ∪ K)ᶜ K (ring f j) g)

def Select : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
    {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Deep a b H f u p n l → 0 < n → depth n w t ≤ l →
    (∀ j, n ≤ j → j ≤ l → bounded a b H (Set.range u) (ring f j) w) →
    ∃ i j D K, n ≤ i ∧ i + pad w t < j ∧ j ≤ l ∧
      K.ncard ≤ w+1 ∧ AtBarrier a b H f u D K i j

def Landing : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l : ℕ}
    {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ},
    AtBarrier a b H f u D K i j → i < j → K.ncard = h+1 →
      ∃ q : Fin (h+1) → V, Surface.Landing a b (outerEdges a b H f j) u D K q

def Rooted : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {d m n l w t : ℕ}
    {a b : E → V} {H : Set E} {f : V → ℕ} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Deep a b H f u p n l → ∀ {D K : Set V} {i j h : ℕ} {q : Fin (h+1) → V},
    n ≤ i → i + pad w t < j → j ≤ l → h ≤ w →
    AtBarrier a b H f u D K i j → Surface.Landing a b (outerEdges a b H f j) u D K q →
    let L := annulus a b H f D j
    Cylinder.linkedDisk (sub a L) (sub b L) q t

end GroupOptimization.GeneralDeltaIP.Rings
