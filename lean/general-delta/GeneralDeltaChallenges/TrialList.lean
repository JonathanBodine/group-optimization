import GeneralDeltaChallenges.Shortlist
import GeneralDeltaChallenges.PeelFlow
import GeneralDeltaChallenges.SmallSets
import GeneralDeltaChallenges.WalkPattern

/-! # A fixed sequence of trials for all targets and profit comparisons -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

open WalkLP

namespace Scan

variable {V : Type} (L : Numbering V)

def arcs := L.node.prod L.node

def iterations := Numbering.fin (arcs L).n

def guesses (K : ℕ) := Numbering.fin (((arcs L).n + 1)^K)

def trials (K : ℕ) :=
  L.prod ((iterations L).prod ((guesses L K).prod Numbering.binary))

variable [Fintype V] (G : Graph V) (A : Finset V) (Z : Solution V)

def current (z : V) (j : ℕ) := Peel.state L z (amount Z z) (traffic G A Z z) j

/-- At a positive iteration the path is independent of all the
choices used to propagate a candidate pattern along it. -/
def trial (K : ℕ) (z : V) (j : Fin (iterations L).n) (q : Fin (guesses L K).n)
    (b : Bool) : Cut V :=
  let p := current L G A Z z j.val
  let D := Peel.path L z p.2
  ⟨0 < p.1, touched D, pattern D z (smallSet (arcs L) K q) b⟩

def array (K : ℕ) (i : Fin (trials L K).n) : Cut V :=
  let d := (trials L K).e i
  trial L G A Z K d.1 d.2.1 d.2.2.1 d.2.2.2

end Scan

def TrialList : Prop :=
  ∀ {V : Type} [Fintype V] (L : Numbering V) (G : Graph V) (A : Finset V) (w : V → ℤ)
    (Z : Solution V) (r : ℕ), Pack G A r → Supported G A w → (model G A w).Cert Z →
    Shortlist G A w (Scan.array L G A Z (48*r))

end GroupOptimization.GeneralDeltaIP.Stable
