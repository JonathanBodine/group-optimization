import GroupOptimization.RAM.IntegerLoops
import GroupOptimization.Minimization.HeightOutput

/-!
# Batched division of two integer arrays

The implementation computes both quotient and remainder at once.
It preserves an arbitrary payload and permits further rational processing
of the two result vectors. Like every other tabulation the empty case
executes no body.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

variable {Ω : Type*} {E : Env Ω} {n : Ω → ℕ}
  {a b : ∀ u, Fin (n u) → ℤ} {payload out : Ω → Value}

/-- Tabulate the pairs and unzip them with two projections. -/
theorem divArrayPass (ha : SP E (fun u ↦ .heights (a u)))
    (hb : SP E (fun u ↦ .heights (b u))) (hs : ∀ u, E.oracle u = silent)
    (pos : ∀ u i, 0 < b u i) :
    ISP E (fun u ↦ .pair (.heights (fun i ↦ a u i / b u i))
      (.heights (fun i ↦ a u i % b u i))) := by
  have hp : ISP E (fun u ↦ .vec (n u) fun i ↦ .integerPair (a u i / b u i) (a u i % b u i)) := by
    refine (ha.len.integer hs).vec fun D l hi ↦ ?_
    have hx := ((ha.pull l).entry hi).both ((hb.pull l).entry hi)
    exact (hx.integer (fun i ↦ (l.oracle i).trans (hs _))).divMod fun _ ↦ pos _ _
  refine hp.post hs fun D _ _ he _ ↦ ?_
  have h := (arg D).congr (fun u ↦ congrFun he u)
  exact (h.len.vector fun _ l hi ↦ ((h.pull l).get (i := fun i ↦ i.2) hi).fst).both
    (h.len.vector fun _ l hi ↦ ((h.pull l).get (i := fun i ↦ i.2) hi).snd)

end GroupOptimization.GroupSFM.Machine.Run
