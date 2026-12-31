import GeneralDeltaChallenges.RepairInterface
import GeneralDeltaChallenges.WallGraphPaths

/-! # A disk interface from connected sets with no alternating ends -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph

def after (n : ℕ) : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 (fun i ↦ i.succ)

def cyclic (n : ℕ) := Clique.cuts id (after n)

def CycleLaws : Prop :=
  ∀ n, constantsOnly (cyclic n) ∧
    (∀ x, (∑ i, cyclic n x i) = 0) ∧
    ∀ y : Bits (Fin (n+1)), (∑ i, y i) = 0 → ∃ x, cyclic n x = y

def Alternating : Prop :=
  ∀ n (x : Bits (Fin (n+1))), 2 < wt (cyclic n x) →
    ∃ i j k l, i < j ∧ j < k ∧ k < l ∧ x i = x k ∧ x j = x l ∧ x i ≠ x j

structure DiskOrder (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) : Prop where
  rim : ∀ i, Adj a b S (p i) (p (after n i))
  avoid : ∀ A B, Tied a b S A → Tied a b S B → Disjoint A B →
    ∀ i j k l, i < j → j < k → k < l → p i ∈ A → p j ∈ B → p k ∈ A → p l ∉ B

def edgeGaps (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) :=
  gaps (edgeSide a b p S) (cyclic n)

def gapRead (a b : E → I) (S : Set E) {n : ℕ} (p : Fin (n+1) → I) :=
  (boundaryMap E (cyclic n)).comp (edgeRead a b p S)

def BoundaryComponent : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
    (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
    ∀ u, Pair.Elementary (edgeGaps a b S p) (gapRead a b S p u) →
    ∀ i j, u (p i) ≠ u (p j) → ∃ A ⊆ {v | u v = u (p i)}, Tied a b S A ∧
      ∀ k, u (p k) = u (p i) → p k ∈ A

def DiskPairs : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
    (n : ℕ) (p : Fin (n+1) → I), DiskOrder a b S p →
    EvenMarks (edgeGaps a b S p) ∧ PairGen (edgeGaps a b S p)

def DiskJoin : Prop :=
  ∀ {E I : Type} [Fintype E] [Fintype I] (a b : E → I) (S : Set E)
    (n : ℕ) (p : Fin (n+1) → I) (R : Relations.Rel E (Fin (n+1))) (k : ℕ),
    DiskOrder a b S p → Pair.Supported (domain R) Sᶜ → repair (gaps R (cyclic n)) k →
    ∃ W, Pair.Join W S ∧ distance (matching (edgeSide a b p S) R) W ≤ k

end GroupOptimization.GeneralDeltaIP.PairRepair
