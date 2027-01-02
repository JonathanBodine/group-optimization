-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.DiscGrow
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lifting homeomorphisms of the circle

Every homeomorphism of the circle lifts to a continuous monotone map of the real line, since the map `exp`
from the line to the circle is a covering map. From this we get that orientation preserving homeomorphisms
are closed under inverse and under conjugation. We also build the homeomorphism that moves a given
arc of the circle onto the upper half circle.
-/

@[expose] public section

namespace GraphMinor.GM19

open Set Topology GraphMinor.Surface

local notation "𝕀" => unitInterval

theorem exists_circle_lift_map (f : C(ℝ, Circle)) : ∃ L : ℝ → ℝ, Continuous L ∧
    ∀ t, Circle.exp (L t) = f t := by
  obtain ⟨z, hz⟩ : ∃ z : ℝ, Circle.exp z = f 0 := ⟨Complex.arg (f 0), Circle.exp_arg _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 z hz
  exact ⟨F, F.continuous, fun t ↦ congrFun hF t⟩

/-- A continuous real function with values in the multiples of `c` on an interval is constant. -/
theorem eq_of_multiples {g : ℝ → ℝ} {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) (hg : ContinuousOn g (Icc a b))
    (hm : ∀ t ∈ Icc a b, ∃ m : ℤ, g t = m * c) : g b = g a := by
  obtain ⟨m, hma⟩ := hm a (left_mem_Icc.mpr hab)
  obtain ⟨n, hnb⟩ := hm b (right_mem_Icc.mpr hab)
  have key : ∀ k : ℤ, ¬ ((k + 1 / 2 : ℝ) * c ∈ uIcc (g a) (g b)) := by
    intro k hk
    obtain ⟨t, ht, he⟩ := intermediate_value_uIcc (uIcc_of_le hab ▸ hg) hk
    rw [uIcc_of_le hab] at ht
    obtain ⟨l, hl⟩ := hm t ht
    rw [hl] at he
    have h1 : (l : ℝ) = k + 1 / 2 := mul_right_cancel₀ hc.ne' he
    have h2 : (2 * l : ℤ) = 2 * k + 1 := by exact_mod_cast (by linarith : (2 * l : ℝ) = 2 * k + 1)
    omega
  by_contra hne
  have hmn : m ≠ n := fun h ↦ hne (by rw [hma, hnb, h])
  rcases lt_or_gt_of_ne hmn with h | h
  · refine key m ?_
    rw [hma, hnb, uIcc_of_le (by gcongr)]
    have h1 : (m + 1 : ℝ) ≤ n := by exact_mod_cast h
    constructor
    · nlinarith
    · nlinarith
  · refine key n ?_
    rw [hma, hnb, uIcc_of_ge (by gcongr)]
    have h1 : (n + 1 : ℝ) ≤ m := by exact_mod_cast h
    constructor
    · nlinarith
    · nlinarith

theorem exp_add_two_pi (t : ℝ) : Circle.exp (t + 2 * Real.pi) = Circle.exp t := by
  rw [Circle.exp_add, Circle.exp_two_pi, mul_one]

/-- Two continuous lifts of the same map differ by a constant. -/
theorem lift_diff_const {L M : ℝ → ℝ} (hL : Continuous L) (hM : Continuous M)
    (h : ∀ t, Circle.exp (L t) = Circle.exp (M t)) (s t : ℝ) : L s - M s = L t - M t := by
  have hpi := Real.pi_pos
  have hm : ∀ t, ∃ m : ℤ, L t - M t = m * (2 * Real.pi) := fun t ↦ by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp (h t)
    exact ⟨m, by rw [hm]; ring⟩
  have hmm : ∀ s t, s ≤ t → L t - M t = L s - M s := fun s t hst ↦
    eq_of_multiples (by positivity) hst (hL.sub hM).continuousOn fun t _ ↦ hm t
  rcases le_total s t with h | h
  · exact (hmm s t h).symm
  · exact hmm t s h

end GraphMinor.GM19
