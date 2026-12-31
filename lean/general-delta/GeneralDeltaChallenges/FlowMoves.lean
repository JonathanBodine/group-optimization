import GeneralDeltaChallenges.FlowCone
import GeneralDeltaChallenges.BitPrograms
import GeneralDeltaChallenges.BasePricing

/-! # An improving flip suffices for signed binary optimization -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Cone

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

variable {n m : ℕ} (f : Fin m → Dart (Fin n)) (d : Fin n → ℤ) (c x : Fin m → ℤ)

def graphCode : Value := .pair (.idx n) (.integerMatrix (Matrix.of (Values f)))

def Improves :=
  bits x ∧ flux f x = 0 ∧ c ⬝ᵥ x ≤ 0 ∧
    ∀ y, bits y → flux f y = 0 → (m : ℤ) * (c ⬝ᵥ x) ≤ c ⬝ᵥ y

def Optimal (yes : Prop) :=
  (yes → bits x ∧ flux f x = d) ∧
    ∀ y, bits y → flux f y = d → yes ∧ c ⬝ᵥ x ≤ c ⬝ᵥ y

def Step : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {c : ∀ i, Fin (m i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (c i)) →
    ∃ x : ∀ i, Fin (m i) → ℤ, BitData src (fun i ↦ .integerVector (x i)) ∧
      ∀ i, Improves (f i) (c i) (x i)

def Optimize : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ}
    {f : ∀ i, Fin (m i) → Dart (Fin (n i))} {d : ∀ i, Fin (n i) → ℤ}
    {c : ∀ i, Fin (m i) → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ graphCode (f i)) → BitData src (fun i ↦ .integerVector (d i)) →
    BitData src (fun i ↦ .integerVector (c i)) →
    ∃ (yes : Ω → Prop) (x : ∀ i, Fin (m i) → ℤ),
      BitData src (fun i ↦ .pair (.bit (decide (yes i))) (.integerVector (x i))) ∧
      ∀ i, Optimal (f i) (d i) (c i) (x i) (yes i)

def FromStep : Prop := Step → Optimize

end GroupOptimization.GeneralDeltaIP.Flow.Cone
