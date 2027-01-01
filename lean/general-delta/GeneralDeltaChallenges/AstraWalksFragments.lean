import GeneralDeltaChallenges.AstraWalksCells

/-! # Branch and leaf data for occurrence lists (N.4) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

namespace Leaf


/-- The occurrences in the concatenation of the lists of arcs. A cycle
is rotated so its closing arc is last. All positions are distinct even if
their arcs agree. Starts mark the nonempty walks. -/
structure Stream (n : ℕ) where
  size : ℕ
  x : ℕ → Fin n
  y : ℕ → Fin n
  w : ℕ → ℚ
  nn : ∀ j, 0 ≤ w j
  starts : Finset ℕ
  closing : Finset ℕ
  zero : 0 < size → 0 ∈ starts
  follows : ∀ i, i+1 < size → i+1 ∉ starts → y i = x (i+1)
  simple : ∀ i j, i ≤ j → j < size → Disjoint (Ioc i j) starts →
    Disjoint (Icc i j) closing →
    Set.InjOn (fun k ↦ if k ≤ j then x k else y j) (Set.Icc i (j+1))

namespace Stream

variable (L : Stream n)

def mass (S : Finset ℕ) := ∑ j ∈ S, L.w j

def inside (T : Mask n) (j : ℕ) := L.x j ∈ T ∧ L.y j ∈ T

def crossing (Y : Mask n) := (range L.size).filter fun j ↦ ¬ (L.x j ∈ Y ↔ L.y j ∈ Y)

def long := (range L.size).filter fun j ↦ 1/16 < L.w j

def skip (B : Finset (Mask n)) := L.closing ∪ L.long ∪ B.biUnion L.crossing

def kept (B : Finset (Mask n)) (T : Mask n) :=
  ((range L.size) \ L.skip B).filter (L.inside T)

/-- Follow a single segment down the branch, suppressing all cuts of
other segments. Z is the ball omitted by the non-intersection child.
For the child outside both balls take their union. -/
inductive Part (T : Mask n) : ℕ → Finset ℕ → Prop
  | zero (S) : Part T 0 S
  | empty (k) : Part T k ∅
  | split {S U : Finset ℕ} {k : ℕ} (Z : Mask n) :
    Disjoint Z T → (∀ j ∈ S, j ∉ U → L.x j ∈ Z ∨ L.y j ∈ Z) →
    2*L.mass U ≤ L.mass S → Part T k U → Part T (k+1) S

structure Branch (C : ℕ) (B : Finset (Mask n)) (T : Mask n) : Prop where
  length : L.mass (range L.size) ≤ C
  count : L.starts.card ≤ C
  closing : L.closing.card ≤ C
  balls : B.card ≤ 2 * height C
  sparse : ∀ Y ∈ B, (L.crossing Y).card ≤ 33*C
  leaf : Depends B T
  segments : ∃ (p : ℕ) (S : Fin p → Finset ℕ), p ≤ 49*C ∧
    (∀ j < L.size, j ∉ L.closing → j ∉ L.long → ∃ i, j ∈ S i) ∧
    ∀ i, L.mass (S i) ≤ 1/16 ∧ L.Part T (depth C) (S i)

def Path (T : Mask n) (S : Finset ℕ) :=
  ∃ i j, i ≤ j ∧ S = Icc i j ∧ (∀ k ∈ S, L.inside T k) ∧
    (∀ k ∈ Ico i j, L.y k = L.x (k+1)) ∧
    Set.InjOn (fun k ↦ if k ≤ j then L.x k else L.y j) (Set.Icc i (j+1))

end Stream

def LeafData : Prop :=
  ∀ {n : ℕ} (L : Stream n) (C : ℕ) (B : Finset (Mask n)) (T : Mask n),
    1 ≤ C → L.Branch C B T → (L.skip B).card ≤ discarded C ∧
    L.mass (L.kept B T) < 1/1000 ∧
    ∃ (p : ℕ) (R : Fin p → Finset ℕ), p ≤ fragments C ∧
      (∀ i, L.Path T (R i)) ∧ Pairwise (fun i j ↦ Disjoint (R i) (R j)) ∧
      univ.biUnion R = L.kept B T

end Leaf
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
