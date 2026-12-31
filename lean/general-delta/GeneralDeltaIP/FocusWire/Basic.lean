import GeneralDeltaChallenges.FocusWire

/-! # The two kinds of consistency equations -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark

variable {M V : Type} {G : Ends M V} {H : Set V} {v : V} {i : M}
    {x y : (V ⊕ M) → Bits M} {z : Bits M}

theorem test_vertex [Fintype M] (x : (V ⊕ M) → Bits M) (v : V) :
    test G H x (.inl v) = if v ∈ H then 0 else
      G.diff (Pi.single v 1) ⬝ᵥ values (first G H) x := by
  by_cases hv : v ∈ H <;> simp [test,hv]

theorem test_edge [Fintype M] (x : (V ⊕ M) → Bits M) (i : M) :
    test G H x (.inr i) = x (first G H i) i - x (last G H i) i := rfl

theorem use_test [Fintype M] (G : Mark.Ends M V) (H : Set V) :
    Use (packet G H) (test G H) := by
  intro x y eq
  have same : values (first G H) x = values (first G H) y :=
    funext fun i ↦ eq _ (show i ∈ packet G H (first G H i) from Or.inl rfl)
  funext c
  cases c with
  | inl v => rw [test_vertex,test_vertex,same]
  | inr i =>
    rw [test_edge,test_edge]
    exact congrArg₂ (· - ·) (congrFun same i)
      (eq _ (show i ∈ packet G H (last G H i) from Or.inr rfl))

end GroupOptimization.GeneralDeltaIP.Focus
