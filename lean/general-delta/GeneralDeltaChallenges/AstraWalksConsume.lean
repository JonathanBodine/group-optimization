import GeneralDeltaChallenges.AstraWalksPortions

/-! # Updating a leaf configuration (N.7) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable (P : Family n k C) (A : Config n k) (s : Fin k → ℚ) (j : Fin k)

def stop (i : Fin k) := sInf {t | A.cur i ≤ t ∧ (P.last i < t ∨ P.x i t ∉ region P A s j)}

def newHead (i : Fin k) := P.x i (min (stop P A s j i) (P.last i))

def update : Config n k where
  cur i := if i ∈ picked P A s j then stop P A s j i else A.cur i
  budget i := if i ∈ picked P A s j then
      if stop P A s j i ≤ P.last i then A.budget i - rho P (head P A i) (newHead P A s j i) else 0
    else A.budget i
  ban i := if i ∈ picked P A s j then region P A s j else A.ban i

def stencil := (region P A s j).filter fun v ↦
  (∃ i ∈ picked P A s j, v ∈ front P (head P A i) (a C)) ∧
  (∃ i ∈ picked P A s j, v ∈ back P (newHead P A s j i) (a C))

def piece := remaining P A ∩ stencil P A s j

def consumed (v : Fin n) := ∃ i ∈ picked P A s j, ∃ t, position P A i t ∧
  t < stop P A s j i ∧ P.x i t = v

def OneStep : Prop :=
  ∀ {n k C : ℕ} (P : Family n k C) (A : Config n k) (s : Fin k → ℚ) (j : Fin k),
    Invariant P A → Choice P A s j →
    let R := remaining P A
    let N := update P A s j
    let S := remaining P N
    let Q := piece P A s j
    let u := head P A j
    (S ⊆ R ∧ Q ⊆ R \ S ∧ Q = (R \ S) ∩ stencil P A s j) ∧
    ((∀ v, consumed P A s j v → v ∈ Q) ∧ u ∈ Q ∧
      ∀ v ∈ Q, P.d v u ≤ 1/4 ∧ P.d u v ≤ 1/4) ∧
    (∀ v, OnPortion P v → v ∈ R → ¬ consumed P A s j v → v ∈ S) ∧
    (R \ (R \ S) = S ∧ Invariant P N)

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
