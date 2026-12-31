import GeneralDeltaChallenges.WalkLoss
import GeneralDeltaChallenges.ReachCode

/-! # Deterministic extraction of low-loss paths from integral traffic -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Peel

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

def live (f : Node V → Node V → ℤ) : Finset (Node V × Node V) :=
  univ.filter fun e ↦ 0 < f e.1 e.2

def path (L : Numbering V) (z : V) (f : Node V → Node V → ℤ) :=
  route L.node (live f) (z,false) (z,true)

def amount (k : ℤ) (f : Node V → Node V → ℤ) (D : Finset (Node V × Node V)) : ℤ :=
  (insert k (D.image fun e ↦ f e.1 e.2)).min' (insert_nonempty _ _)

def next (L : Numbering V) (z : V) (k : ℤ) (f : Node V → Node V → ℤ) :
    ℤ × (Node V → Node V → ℤ) :=
  let D := path L z f
  let δ := amount k f D
  (k - δ, fun u v ↦ f u v - δ * pulse D u v)

def state (L : Numbering V) (z : V) (k : ℤ) (f : Node V → Node V → ℤ) :
    ℕ → ℤ × (Node V → Node V → ℤ)
  | 0 => (k,f)
  | j+1 =>
    let p := state L z k f j
    next L z p.1 p.2

def Residual : Prop :=
  ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
    {f : Node V → Node V → ℤ}, Flow f z k → ∀ j : ℕ,
    let p := state L z k f j
    Flow p.2 z p.1 ∧ p.1 ≤ k ∧ p.2 ≤ f ∧
      (0 < p.1 → Thin (path L z p.2) (z,false) (z,true) ∧ path L z p.2 ⊆ live f)

/-- The path list depends only on the ordered flow data. The set used
to measure loss may be chosen after all the paths are fixed. -/
def CheapPath : Prop :=
  ∀ {V : Type} [Fintype V] (L : Numbering V) {z : V} {k : ℤ}
    {f : Node V → Node V → ℤ}, Flow f z k → ∀ (K : ℕ) (S : Finset V),
    0 < k → misses f S ≤ (K : ℤ) * k →
      ∃ j : Fin (L.node.n * L.node.n),
        0 < (state L z k f j.val).1 ∧
          misses (pulse (path L z (state L z k f j.val).2)) S ≤ (K : ℤ)

end GroupOptimization.GeneralDeltaIP.Stable.Peel
