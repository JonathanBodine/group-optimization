import GeneralDeltaIP.SharpCompression.Factor
import GeneralDeltaIP.Intersection.Shared
import GeneralDeltaIP.StackedBound.Pivot
import GeneralDeltaIP.Complement.Basic

/-! # Compressing a pair of rational row spaces at their original caps

Extend a basis of the integral points of the equation space to a
basis of the integral points of the joint space. Taking the added
rows as gains gives a saturated presentation at both stages, so
neither bound on the maximal minors needs to increase.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Saturation Cap Intersection

private theorem basis_minors {N d : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {X : Submodule ℚ (Fin N → ℚ)} (b : Basis J ℤ (integralPoints X)) (cap : rho X ≤ d) :
    MaxMinors (Matrix.of fun i ↦ (b i).val) d := by
  refine ⟨?_, fun I ↦ (maximal_bound b I).trans cap⟩
  obtain ⟨I, eq⟩ := attains b
  exact ⟨I, Int.natAbs_ne_zero.mp (eq.trans_ne (rho_pos X).ne')⟩

theorem integralCompression : IntegralCompression := by
  intro N h r d T W top joint
  let b := Module.finBasis ℤ (integralPoints (rowSpace T))
  obtain ⟨s, hs, B, first⟩ := Intersection.extend
    (show rowSpace T ≤ rowSpace T ⊔ rowSpace W from le_sup_left) b
  let V : Matrix (Fin s) (Fin N) ℤ := Matrix.of fun i ↦ (B (.inr i)).val
  have split : fromRows (rows b) V = Matrix.of fun i ↦ (B i).val := by
    ext (i | i) j
    · exact congrFun (first i).symm j
    · rfl
  obtain ⟨A, C, eq⟩ := SharpCompression.factor B split
  have same := (presents_rows b).2
  refine ⟨_, s, rows b, V, C, ?_, ⟨basis_minors b top, ?_⟩, same, ?_,
    SharpCompression.restrict same eq⟩
  · rw [finrank_integralPoints] at hs
    omega
  · rw [split]
    exact basis_minors B joint
  rw [← Complement.stack_space, ← StackedBound.span_of_stack, split]
  exact display_span B

theorem sharpCompression : SharpCompression := by
  intro N h r a d T W top joint bound
  obtain ⟨t, s, U, V, _, size, frame, same, both, _⟩ := integralCompression T W top joint
  exact ⟨t, s, U, V, size.trans_le bound, frame, same, both⟩

end GroupOptimization.GeneralDeltaIP.Gain
