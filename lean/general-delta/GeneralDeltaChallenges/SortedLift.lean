import GeneralDeltaChallenges.PortIntegral
import GeneralDeltaChallenges.CircuitIntervals
import GeneralDeltaChallenges.Interpolation

/-! # Sorted terminal heights for a private potential block -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Gain Matrix

namespace Sorted

variable {n k : ℕ}

/-- The two edges of a path encode all three possible terminal differences. -/
def shift (a b c : Fin n → ℤ) (N : ℕ) (h : Fin 3 → ℤ) :=
  (N : ℤ) • c + (h 0 - h 1) • a + (h 1 - h 2) • b

def Fiber (T : Matrix (Fin k) (Fin n) ℤ) (a b c : Fin n → ℤ)
    (N : ℕ) (h : Fin 3 → ℤ) (x : Fin n → ℤ) :=
  ∃ v, (realMatrix T)ᵀ *ᵥ v = realGain (x - shift a b c N h)

def Bounds (I : Box n) (N : ℕ) (x : Fin n → ℤ) :=
  ∀ i, (N : ℤ) * I.lower i ≤ x i ∧ x i ≤ (N : ℤ) * I.upper i

def layer (N : ℕ) (h : Fin 3 → ℤ) (j : Fin N) (i : Fin 3) : ℤ :=
  (h i + j.val) / N

end Sorted

open Sorted

def SortedPeel : Prop :=
  ∀ {n k t N : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b c x : Fin n → ℤ}
    {u v : Fin t → ℚ} {h : Fin 3 → ℤ} {I : Box n},
    PortMinor.Given T a b u v → Bounds I (N+1) x → Fiber T a b c (N+1) h x →
    ∃ y, I.Contains y ∧ Fiber T a b c 1 (layer (N+1) h 0) y ∧
      Bounds I N (x-y) ∧ Fiber T a b c N (h - layer (N+1) h 0) (x-y)

def SortedLift : Prop :=
  ∀ {n k t N : ℕ} {T : Matrix (Fin k) (Fin n) ℤ} {a b c x : Fin n → ℤ}
    {u v : Fin t → ℚ} {h : Fin 3 → ℤ} {I : Box n},
    0 < N → PortMinor.Given T a b u v → Bounds I N x → Fiber T a b c N h x →
    ∃ y : Fin N → Fin n → ℤ, (∑ j, y j) = x ∧ (∑ j, layer N h j) = h ∧
      ∀ j, I.Contains (y j) ∧ Fiber T a b c 1 (layer N h j) (y j)

end GroupOptimization.GeneralDeltaIP.Terrain
