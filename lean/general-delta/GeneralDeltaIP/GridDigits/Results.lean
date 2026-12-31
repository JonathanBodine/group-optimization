import GeneralDeltaChallenges.GridDigits
import GroupOptimization.GroupConstrainedIP.OrderedEquations
import GroupOptimization.LP.Product

/-! # A separating weight for the doubled grid

The coordinate differences have magnitude at most four times the
radius. Use the width lemma of Paper II with two extra units of slack,
so that its radix agrees with the one used for the box.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Matrix GroupConstrainedIP GroupConstrainedIP.Stages GroupSFM.Machine
open GroupConstrainedIP.orderedEquations_aux_search (Width uniqueCost)

private theorem gridWidth (n k : ℕ) :
    Width {x : Fin n → ℤ | restricts k x} (4 * k + 2) := by
  intro x hx y hy j
  have a := abs_le.mp (hx j)
  have b := abs_le.mp (hy j)
  rw [abs_le]
  omega

private theorem asDigits {n : ℕ} (k : ℕ) (w : Fin n → ℤ) :
    tilt k w = uniqueCost (4 * k + 2) w := by
  have radix : base k = ((4 * k + 2 : ℕ) : ℤ) + 1 := by unfold base; omega
  funext j
  simp [tilt, radix, uniqueCost, orderedEquations_aux_search.tilt,
    orderedEquations_aux_search.digits]

theorem gridDigits : GridDigits := by
  intro n k w
  rw [asDigits]
  constructor
  · intro x y hx hy h
    apply (gridWidth n k).injective w hx hy
    simpa only [evaluate_int] using h
  intro x y hx hy h
  simpa only [evaluate_int] using (gridWidth n k).strict (c := w) hx hy
    (by simpa only [evaluate_int] using h)

theorem tiltCode {Ω : Type} {E : Env Ω} {n k : Ω → ℕ} {w : ∀ i, Fin (n i) → ℤ}
    (size : SP E (fun i ↦ .idx (k i)))
    (data : SP E (fun i ↦ .integerVector (w i))) :
    SP E (fun i ↦ .integerVector (tilt (k i) (w i))) := by
  have radix : SP E (fun i ↦ .rat (base (k i))) :=
    (((Run.const E 4).mul size).add (Run.const E 3)).castQ.congr fun _ ↦ by simp [base]
  have scale := radix.powQ data.len
  refine data.len.vector fun _ l j ↦ ?_
  have high := (scale.pull l).mulQ ((data.pull l).entry j)
  exact (high.addQ ((radix.pull l).powQ j)).congr fun _ ↦ by simp [tilt]

end GroupOptimization.GeneralDeltaIP.Stable.Box
