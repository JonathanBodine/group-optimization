import GeneralDeltaChallenges.WordSplit

/-! # Rounding on bounded unions of parts

In the splitting argument of 0fb6a692a7955117 it suffices to round a
fractional vector constant on each part of a maximum partition. Signs
are assigned to whole parts. The integral result can use any subword
of the indicated signed union.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset

variable {N h r m : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)

structure Partition (z : Fin N → ℤ) (f : Fin m → Fin N → ℤ) : Prop where
  binary : ∀ i j, f i j = 0 ∨ f i j = 1
  ker : ∀ i, T *ᵥ f i = 0
  nonempty : ∀ i, f i ≠ 0
  total : ∑ i, f i = z

structure Maximum (z : Fin N → ℤ) (f : Fin m → Fin N → ℤ) : Prop
    extends Partition T z f where
  maximal : ∀ {t : ℕ} (g : Fin t → Fin N → ℤ), Partition T z g → t ≤ m

def SignedUnion (f : Fin m → Fin N → ℤ) (s : Fin m → ℤ) : Fin N → ℤ :=
  ∑ i, s i • f i

def readings (W : Matrix (Fin r) (Fin N) ℤ) (f : Fin m → Fin N → ℤ) :
    Fin m → Fin r → ℤ := fun i ↦ W *ᵥ f i

def realGain (v : Fin r → ℤ) : Fin r → ℝ := fun i ↦ (v i : ℝ)

def OnParts (W : Matrix (Fin r) (Fin N) ℤ) (f : Fin m → Fin N → ℤ)
    (c L : ℕ) (ε : ℝ) : Prop :=
  ∀ (s : Fin m → ℤ) (b : Fin m → ℝ) (p : Fin r → ℤ),
    (∀ i, -1 ≤ s i ∧ s i ≤ 1) → (univ.filter (fun i ↦ s i ≠ 0)).card ≤ c →
    (∀ i, 0 ≤ b i ∧ b i ≤ ε) →
    (∑ i, (b i * (s i : ℝ)) • realGain (readings W f i)) = (L : ℝ) • realGain p →
    ∃ u : Fin N → ℤ, T *ᵥ u = 0 ∧ W *ᵥ u = (L : ℤ) • p ∧
      ∀ j, min 0 (SignedUnion f s j) ≤ u j ∧ u j ≤ max 0 (SignedUnion f s j)

def UnionRounding (a d : ℕ) : Prop :=
  ∀ c : ℕ, ∃ (ε : ℝ) (L : ℕ), 0 < ε ∧ 0 < L ∧
    ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ),
      r ≤ a → BoundedStack T W d →
      ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 →
      ∀ {m : ℕ} (f : Fin m → Fin N → ℤ), Maximum T z f → OnParts T W f c L ε

/-- A maximum partition can be chosen with boundedly many distinct gains. -/
def BoundedTypes (a d : ℕ) : Prop :=
  ∃ K : ℕ, ∀ {N h r : ℕ} (T : Matrix (Fin h) (Fin N) ℤ)
    (W : Matrix (Fin r) (Fin N) ℤ), r ≤ a → BoundedStack T W d →
    ∀ (z : Fin N → ℤ), (∀ i, z i = 0 ∨ z i = 1) → T *ᵥ z = 0 → z ≠ 0 →
      ∃ (m : ℕ) (f : Fin m → Fin N → ℤ), Maximum T z f ∧
        (univ.image (readings W f)).card ≤ K

def TypeReduction : Prop := ∀ a d, UnionRounding a d → BoundedTypes a d

def UnionReduction : Prop := ∀ a d, UnionRounding a d → TUSplitting a d

def GeneralSplitting : Prop := ∀ a d, 0 < d → TUSplitting a d

end GroupOptimization.GeneralDeltaIP.Gain
