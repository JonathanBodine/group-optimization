import GeneralDeltaChallenges.SortedScore

/-! # Localizing a strict improvement in doubled height space -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

variable {V : Type}

def evenMid (x y : V → ℤ) (i : V) := evenHalf (x i + y i)

def oddMid (x y : V → ℤ) (i : V) := oddHalf (x i + y i)

def Midpoint (D : (V → ℤ) → Prop) (F : (V → ℤ) → ℤ) : Prop :=
  ∀ ⦃x y⦄, D x → D y → D (evenMid x y) ∧ D (oddMid x y) ∧
    F x + F y ≤ F (evenMid x y) + F (oddMid x y)

/-- A temporary maximizer can only improve by moving some of the
coordinates that it moved away from the even center. -/
def MidpointBox : Prop :=
  ∀ {V : Type} [Fintype V] {D : (V → ℤ) → Prop} {F : (V → ℤ) → ℤ} {x z : V → ℤ},
    Midpoint D F → (∀ i, x i % 2 = 0) → D z → (∀ i, |z i - x i| ≤ 1) →
    (∀ u, D u → (∀ i, |u i - x i| ≤ 1) → F u ≤ F z) →
    (∃ u, D u ∧ F z < F u) →
    ∃ y, D y ∧ F z < F y ∧ (∀ i, |y i - z i| ≤ 1) ∧ ∀ i, z i = x i → y i = z i

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
