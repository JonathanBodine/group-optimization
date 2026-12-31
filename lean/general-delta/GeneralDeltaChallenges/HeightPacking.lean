import GeneralDeltaChallenges.FlowPacking
import Mathlib.Order.UpperLower.Basic

/-!
# Fractional packing for ordered potentials

After contraction, sources and sinks bound the number of pairs on
which total increase must be measured. The occurrence constraint
concerns full occurrences, allowing several compared pairs at once.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Gain

variable {V ι E : Type} [Preorder V] (occ : E → Finset V)

def Straddles (S : Finset V) (U : Set V) : Prop :=
  (∃ x ∈ S, x ∈ U) ∧ (∃ x ∈ S, x ∉ U)

def UpCut (U : Set V) : Prop :=
  IsUpperSet U ∧ U.Nonempty ∧ Uᶜ.Nonempty

def CutLimit (k : ℕ) : Prop :=
  ∀ n : ℕ, ∀ U : Fin n → Set V, (∀ i, UpCut (U i)) →
    (∀ e i j, Straddles (occ e) (U i) → Straddles (occ e) (U j) → i = j) → n ≤ k

def Extremes (V : Type) [Preorder V] (k : ℕ) : Prop :=
  ∃ A B : Finset V, A.card ≤ k ∧ B.card ≤ k ∧
    ∀ x : V, (∃ a ∈ A, a ≤ x) ∧ (∃ b ∈ B, x ≤ b)

def HeightRange : Prop :=
  ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
    0 ≤ L → CutLimit occ k → ∀ H : V → ℝ, Monotone H →
    (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e, H y - H x ≤ L) →
    ∀ x y, H y - H x ≤ ((k : ℝ) + 1) * (L + 1)

def Increases (g : V → ℤ) : Prop :=
  Monotone g ∧ ∃ x y, x ≤ y ∧ g x < g y

def HeightPacking : Prop :=
  ∀ {V E : Type} [Preorder V] (occ : E → Finset V) (k : ℕ) (L : ℝ),
    0 ≤ L → CutLimit occ k → Extremes V k →
    ∀ {ι : Type} [Fintype ι] (g : ι → V → ℤ) (w : ι → ℝ),
      (∀ i, Increases (g i)) → (∀ i, 0 ≤ w i) →
      (∀ e, ∀ x ∈ occ e, ∀ y ∈ occ e,
        ∑ i, w i * ((g i y : ℝ) - (g i x : ℝ)) ≤ L) →
      ∑ i, w i ≤ (k : ℝ)^2 * ((k : ℝ) + 1) * (L + 1)

end GroupOptimization.GeneralDeltaIP.Packing
