import GeneralDeltaChallenges.Detection

/-! # Packing bound for signed potential displays from the normalized minor cap -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP Cap
open scoped Classical

namespace Reading

open Stable.Clause (Literal)

variable {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ)

def internal (B : Finset (Fin m)) (e : Fin N) :=
  ∃ (s : Bool) (i j : Literal (Fin m)), i.1 ∈ B ∧ j.1 ∈ B ∧ i.1 ≠ j.1 ∧
    row A (e,s) = unit i + unit j

def Anchor : Prop :=
  ∀ {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (B : Finset (Fin m)),
    ¬ Stable.Clause.Balanced (physical A) B →
    ∃ i ∈ B, ∀ x : Fin m → ℤ, (∀ e, internal A B e → (A *ᵥ x) e = 0) → x i = 0

def EvenRead : Prop :=
  ∀ {N m p : ℕ} (A : Matrix (Fin N) (Fin m) ℤ) (B : Fin p → Finset (Fin m)),
    Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    ∀ b : Fin p → ℤ, ∃ x : Fin m → ℤ, (∀ i, ∀ j ∈ B i, x j = b i) ∧
      ∀ i e, internal A (B i) e → Even ((A *ᵥ x) e)

def PackBound : Prop :=
  ∀ {N p : ℕ} (C : Chart N), C.R * C.A = 1 →
    ∀ B : Fin p → Finset (Fin C.m), Pairwise (fun i j ↦ Disjoint (B i) (B j)) →
    (∀ i, ¬ Stable.Clause.Balanced (physical C.A) (B i)) →
      2 ^ p ≤ rho (rowSpace C.proj)

end Reading

end GroupOptimization.GeneralDeltaIP.Gain
