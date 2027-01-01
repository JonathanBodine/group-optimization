import GeneralDeltaChallenges.AstraWalksCone

/-! # Lemma M.2. Edge-dependent routings with individual directed capacities -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks

open Finset Matrix GeneralDeltaIP.Flow
open scoped Classical

variable {V I : Type} [Fintype I]

def axis (d : Dart V) (v : V) : ℤ :=
  (if d.tail.1 = v then 1 else 0) - (if d.head.1 = v then 1 else 0)

def capAt (z : I → ℝ) (e i : I) := if e = i then 0 else z i

/-- The two slots for the distinguished edge have capacity zero. -/
def Lifts (f : I → Dart V) (z : I → ℝ) (a : I → I → Bool → ℝ) : Prop :=
  0 ≤ z ∧ balance f z = 0 ∧
    (∀ e i b, 0 ≤ a e i b ∧ a e i b ≤ capAt z e i) ∧
    ∀ e v, (∑ i, (axis (f i) v : ℝ) * (a e i true - a e i false)) =
      (axis (f e) v : ℝ) * z e

abbrev LiftRows (V I : Type) := V ⊕ (I × V) ⊕ (I × I × Bool)
abbrev LiftCols (I : Type) := I ⊕ (I × I × Bool) ⊕ (I × I × Bool)

def Projection : Prop :=
  ∀ {V I : Type} [Fintype V] [Fintype I] (f : I → Dart V),
    (∀ z, RealCuts f z ↔ ∃ a, Lifts f z a) ∧
    Fintype.card (LiftRows V I) = Fintype.card V + Fintype.card I * Fintype.card V +
      2 * (Fintype.card I)^2 ∧
    Fintype.card (LiftCols I) = Fintype.card I + 4 * (Fintype.card I)^2 ∧
    ∃ M : Matrix (LiftRows V I) (LiftCols I) ℤ, (∀ i j, |M i j| ≤ 1) ∧
      ∀ z a, Lifts f z a ↔ ∃ x : LiftCols I → ℝ,
        0 ≤ x ∧ (M.map (Int.cast : ℤ → ℝ)) *ᵥ x = 0 ∧
          (∀ i, x (.inl i) = z i) ∧ (∀ e i b, x (.inr (.inl (e,i,b))) = a e i b)

end GroupOptimization.GeneralDeltaIP.AstraWalks
