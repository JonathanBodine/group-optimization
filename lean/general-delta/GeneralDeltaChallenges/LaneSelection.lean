import GeneralDeltaChallenges.FenceObstruction

/-! # Ordered subsets of ports closed under an exterior pairing -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {k m w : ℕ}

/-- Adjacent pairs carry one label. The first half reads forwards then
backwards, and the second half repeats it. -/
def lane (k : ℕ) (i : Fin (8*k)) : ℕ :=
  let j := i.val % (4*k)
  min j (4*k - 1 - j) / 2

abbrev Ports (m w : ℕ) := (Fin m × Bool) ↪ (Bool × Fin w)

def inLane (a : Bool → Fin (8*k) → Fin w) (l : ℕ) (z : Bool × Fin w) : Prop :=
  ∃ i, lane k i = l ∧ a z.1 i = z.2

structure Selection (M : Ports m w) (a : Bool → Fin (8*k) → Fin w) : Prop where
  ordered : ∀ d, StrictMono (a d)
  covered : ∀ d i, ∃ x, M x = (d, a d i)
  closed : ∀ j l, inLane a l (M (j,false)) ↔ inLane a l (M (j,true))

def mixedEnds (M : Ports m w) :=
  univ.filter fun j ↦ (M (j,false)).1 ≠ (M (j,true)).1

def pureEnds (M : Ports m w) (d : Bool) :=
  univ.filter fun j ↦ (M (j,false)).1 = d ∧ (M (j,true)).1 = d

def sideEnds (M : Ports m w) (d : Bool) :=
  univ.filter fun x ↦ (M x).1 = d

def MixedOrder : Prop :=
  ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w), u ≤ (mixedEnds M).card →
    ∃ a : Bool → Fin (8*k) → Fin w, Selection M a

def PureOrder : Prop :=
  ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w),
    (∀ d, u ≤ (pureEnds M d).card) →
    ∃ a : Bool → Fin (8*k) → Fin w, Selection M a

def LaneSelection : Prop :=
  ∀ k : ℕ, 0 < k → ∃ u : ℕ, ∀ {m w : ℕ} (M : Ports m w),
    (∀ d, u ≤ (sideEnds M d).card) →
    ∃ a : Bool → Fin (8*k) → Fin w, Selection M a

end GroupOptimization.GeneralDeltaIP.Flow
