import GeneralDeltaChallenges.Numbering
import GeneralDeltaChallenges.WalkUnit

/-! # Reachability and sparsifying the support of a directed path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset Matrix
open scoped Classical

variable {W : Type} [Fintype W]

def visit (D : Finset (W × W)) (s : W) : ℕ → Finset W
  | 0 => {s}
  | k+1 =>
    let R := visit D s k
    univ.filter fun v ↦ v ∈ R ∨ ∃ u ∈ R, (u,v) ∈ D

/-- Try deleting each arc in a fixed enumeration. -/
def prune (L : Numbering W) (D : Finset (W × W)) (s t : W) : ℕ → Finset (W × W)
  | 0 => D
  | k+1 =>
    let F := prune L D s t k
    if h : k < (L.prod L).n then
      let B := F.erase ((L.prod L).e ⟨k,h⟩)
      if CanReach B s t then B else F
    else F

def route (L : Numbering W) (D : Finset (W × W)) (s t : W) :=
  prune L D s t (L.prod L).n

def VisitAll : Prop :=
  ∀ {W : Type} [Fintype W] (L : Numbering W) (D : Finset (W × W)) (s t : W),
    t ∈ visit D s L.n ↔ CanReach D s t

def ThinRoute : Prop :=
  ∀ {W : Type} (L : Numbering W) (D : Finset (W × W)) (s t : W), CanReach D s t →
    route L D s t ⊆ D ∧ Thin (route L D s t) s t

end GroupOptimization.GeneralDeltaIP.Stable
