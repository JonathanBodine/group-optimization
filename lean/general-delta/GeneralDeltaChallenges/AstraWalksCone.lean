import GeneralDeltaChallenges.FlowCone
import Mathlib.Basic.Real.Basic

/-! # Appendix M. The real cone in residual coordinates -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow Flow.Cone
open scoped Classical

variable {V I : Type} [Fintype I] (f : I → Dart V)

def indic (F : Finset I) (e : I) : ℤ := if e ∈ F then 1 else 0

/-- All binary changes, including the zero change. -/
abbrev Change := {F : Finset I // flux f (indic F) = 0}

def balance (z : I → ℝ) (v : V) := ∑ i, (Values f i v : ℝ) * z i

def RealCuts (z : I → ℝ) : Prop :=
  0 ≤ z ∧ balance f z = 0 ∧
    ∀ S e, crosses S (f e) → 2 * z e ≤ ∑ i, if crosses S (f i) then z i else 0

def ChangesCone : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V) (z : I → ℝ),
    RealCuts f z ↔
      ∃ w : Change f → ℝ, (∀ x, 0 ≤ w x) ∧ ∀ i, z i = ∑ x, w x * (indic x.val i : ℝ)

end GroupOptimization.GeneralDeltaIP.AstraWalks
