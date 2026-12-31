import GeneralDeltaChallenges.Flexible

/-! # Attainable totals of signed coordinates in a box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix

variable {n m : ℕ} {K : Type} [CommRing K]

def totals (π : Fin n → Fin m) (s : Fin n → ℤ) (x : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then (s i : K) * x i else 0

def loSum [LinearOrder K] (π : Fin n → Fin m) (s : Fin n → ℤ)
    (l u : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then min ((s i : K) * l i) ((s i : K) * u i) else 0

def hiSum [LinearOrder K] (π : Fin n → Fin m) (s : Fin n → ℤ)
    (l u : Fin n → K) (j : Fin m) :=
  ∑ i, if π i = j then max ((s i : K) * l i) ((s i : K) * u i) else 0

def SignedIntervals : Prop :=
  ∀ {K : Type} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m : ℕ} (π : Fin n → Fin m) (s : Fin n → ℤ) (l u : Fin n → K),
    (∀ i, |s i| = 1) → (∀ i, l i ≤ u i) → ∀ y : Fin m → K,
      (∀ j, loSum π s l u j ≤ y j ∧ y j ≤ hiSum π s l u j) ↔
        ∃ x, (∀ i, l i ≤ x i ∧ x i ≤ u i) ∧ totals π s x = y

end GroupOptimization.GeneralDeltaIP.Terrain
