import GeneralDeltaChallenges.SiteMotion

/-! # Pairing opposite layers of common height totals -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Matrix

def slice (N : ℕ) (a : ℤ) (j : Fin N) := (a + j.val) / N

def center {t : ℕ} (N : ℕ) (h : Fin t → ℤ) (j : Fin N) (i : Fin t) :=
  slice N (h i) j + slice N (h i) j.rev

def AverageBounds : Prop :=
  ∀ {t N : ℕ} (h : Fin t → ℤ), 0 < N →
    (∑ j, center N h j) = (2:ℤ) • h ∧
    (∀ (j : Fin N) i (l u : ℤ), N*l ≤ 2*h i → 2*h i ≤ N*u →
      l ≤ center N h j i ∧ center N h j i ≤ u) ∧
    ∀ (A : Placement t) (j : Fin N),
      place A (center N h j) = center N (place A h) j ∧
      ∀ i k (l u : ℤ), N*l ≤ place A h i - place A h k →
        place A h i - place A h k ≤ N*u →
        2*l ≤ place A (center N h j) i - place A (center N h j) k ∧
          place A (center N h j) i - place A (center N h j) k ≤ 2*u

def SortedAverage : Prop :=
  ∀ {t n k N : ℕ} {D : Site n k} (A : Placement t) {h : Fin t → ℤ} {x : Fin n → ℤ},
    0 < N → D.Valid → D.total (place A h) N x →
    (∀ j, D.doubled (place A (center N h j))) ∧
      2 * (D.w ⬝ᵥ x) ≤ ∑ j, D.doubleScore (place A (center N h j))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
