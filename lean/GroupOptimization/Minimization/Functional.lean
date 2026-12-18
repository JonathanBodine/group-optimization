module

public import GroupOptimization.Minimization.Depth
public import GroupOptimization.Minimization.Explicit

/-!
# Constrained minimization reduced to a full-cube routine

Paper I, Theorem 1.1, functional reduction. The depth, the joint candidate
list and the per-residue answers are all fixed by the construction. This
statement separates the ordinary full-cube solver and execution costs.
-/

@[expose] public section

namespace GroupOptimization.GroupSFM

variable {V G : Type*} [DecidableEq V] [Fintype V] [AddCommGroup G] [Fintype G]
  [DecidableEq G]

/-- Functional correctness and request counts with the positive-set bound discharged.
The request list includes even empty or conflicting restrictions. -/
theorem explicit_all_labels {vs : List V} {d : Presentation V} {f : Finset V → ℚ}
    {solve : Cube V ℚ} (all : ∀ v, v ∈ vs) (once : vs.Nodup)
    (hf : SubmodularOn d.family f) (hs : SolvesCube solve) (g : V → G) :
    let h := depth G
    let n := Fintype.card V
    let xs := candidates vs h (explicit vs d f solve)
    (requests vs h).length = (n + 1) ^ (2 * h + 1) ∧
    (∀ a ∈ requests vs h, a.1.card ≤ h ∧ a.2.card ≤ h + 1) ∧
    xs.length ≤ (n + 1) ^ (2 * h) ∧ Covers d.family f g xs ∧
    ∀ r, OptimalReply (fiber d.family g r) f (optimize vs d f solve h g r) :=
  enumerate all once d.ring hf (explicit_calls all hf hs _) g

end GroupOptimization.GroupSFM
