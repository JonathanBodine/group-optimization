import GeneralDeltaChallenges.GoodPrice
import GeneralDeltaIP.StableValue.Core

/-! # Transporting a price gap to the fractional core -/

namespace GroupOptimization.GeneralDeltaIP.Stable

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {G : Graph V} {A Y : Finset V} {v : V → ℤ} {x : V → ℚ}

/-- After cancelling the fixed ones the target beats three times the
best core value minus the total core weight. -/
private theorem core_gap (sub : Y ⊆ A) (ind : Independent G Y) (good : goodPrice G A v Y)
    (opt : Relax.Optimal G A v x) (facts : Relax.CoreFacts G A v x) :
    3 * alpha G (Relax.core x) (Relax.mask v (Relax.core x)) <
      (∑ i ∈ Relax.core x, v i) + ∑ i ∈ Y ∩ Relax.core x, v i := by
  obtain ⟨y, feasible, gap⟩ := good
  have best := opt.best y feasible
  rw [coreAlpha facts, Int.cast_add] at gap
  rw [facts.value] at best
  have upper : ((∑ i ∈ Y, v i : ℤ) : ℚ) ≤
      ((∑ i ∈ Relax.ones x, v i : ℤ) : ℚ) + ((∑ i ∈ Y ∩ Relax.core x, v i : ℤ) : ℚ) := by
    rw [← Int.cast_add]
    exact Int.cast_le.mpr (facts.bound Y sub ind)
  rw [← Int.cast_lt (R := ℚ), Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  linarith

theorem goodCapture : GoodCapture := by
  intro V _ m G A v Y sub ind good x opt facts a spec
  let T := Relax.core x
  let w := Relax.mask v T
  have gap : 3 * alpha G T w < (∑ i ∈ T, w i) + ∑ i ∈ Y, w i := by
    have sum (S : Finset V) : ∑ i ∈ S, w i = ∑ i ∈ S ∩ T, v i := by
      simp only [w, Relax.mask, ← sum_filter, filter_mem_eq_inter]
    rw [sum T, inter_self, sum Y]
    exact core_gap sub ind good opt facts
  have strict (S : Finset V) (hs : S ⊆ T) (stable : Independent G S) :
      deficit w T Y < 3 * deficit w T S := by
    have bound : (∑ i ∈ S, w i) ≤ alpha G T w := le_alpha hs stable
    unfold deficit
    omega
  have ready : ∃ j, (a j).ready := by
    by_contra none
    obtain ⟨S, hs, stable, zero⟩ := spec.empty none
    have lt := strict S hs stable
    rw [zero, mul_zero] at lt
    exact lt.not_ge (spec.upper Y ind)
  exact spec.covers ready Y ind (fun S hs stable ↦ (strict S hs stable).le)

end GroupOptimization.GeneralDeltaIP.Stable
