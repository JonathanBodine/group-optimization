import GeneralDeltaChallenges.HeightContract
import GeneralDeltaChallenges.HeightBound

/-! # Local zero certificates for signed heights -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

namespace Atlas

variable (D : Atlas n)

def Close (B : Finset D.V) (r : ℕ) (w : D.V) :=
  ∃ v ∈ B, D.G.Near univ r v w

def touches (B : Finset D.V) (r : ℕ) (i : D.I) :=
  ∃ w, D.sites i w ∧ D.G.rev w ≠ w ∧ D.Close B r w

def zone (B : Finset D.V) (r : ℕ) :=
  univ.filter fun i ↦ D.touches B r (D.owner i)

/-- Free comparisons and those meeting a ground point both have
a length. Its value counts active coordinates in the test. -/
def Step (j : D.J) (a b : D.V) :=
  (D.left j = a ∧ D.right j = b) ∨ (D.right j = a ∧ D.left j = b) ∨
  (D.G.rev (D.left j) = a ∧ D.G.rev (D.right j) = b) ∨
  (D.G.rev (D.right j) = a ∧ D.G.rev (D.left j) = b)

inductive Path (F : Finset (Fin n)) : ℕ → D.V → D.V → Prop
  | here (v) : Path F 0 v v
  | cons {j a b c m} (step : D.Step j a b) (tail : Path F m b c) :
      Path F ((D.live F j).card + m) a c

end Atlas

def Opposite : Prop :=
  ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Bounded F H →
    ∀ v, ∃ m ≤ 2*H, D.Path F m v (D.G.rev v)

def Anchor : Prop :=
  ∀ {n H : ℕ} (D : Atlas n) (F : Finset (Fin n)), D.Valid → D.Clean F →
    D.Bounded F H → ∀ (B : Finset D.V), D.G.Stable B →
    ∀ v ∈ B, ∃ Z ⊆ D.zone B (2*H), Z.card ≤ 2*H ∧ D.Forced (F \ Z) v

def ShortDrop : Prop :=
  ∀ {n k q K H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
    (F : Finset (Fin n)), D.Valid → D.Clean F → D.Presents U F → D.Bounded F H →
    D.G.Pack univ (q+1) → D.G.Short univ K →
      ∃ (Z : Finset (Fin n)) (E : Atlas n), Z.card ≤ 2*(K+1)*(2*H) ∧
        E.Valid ∧ E.Presents U (F \ Z) ∧ E.Bounded (F \ Z) H ∧ E.G.Pack univ q

end GroupOptimization.GeneralDeltaIP.Terrain
