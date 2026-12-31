import GeneralDeltaChallenges.HeightAnchor
import GeneralDeltaChallenges.HeightBalanced

/-! # Cutting out signed heights while retaining a margin -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain

open Finset Matrix Module Function
open Gain
open GroupOptimization.GeneralDeltaIP.Flow
open scoped Classical

variable {n N h k r a d : ℕ}

def reach (H : ℕ) (δ : ℝ) := 2*H + 1 + ⌊(H : ℝ) / δ⌋₊

def room (H : ℕ) := 2*(H : ℝ)+1

namespace Atlas

variable (D : Atlas n) (B : Finset D.V) (H : ℕ) (δ : ℝ) (p q : D.V → ℝ)

/-- Pay for each step beyond the initial neighborhood by a decrease
of at least the margin in absolute height. -/
def erase (v : D.V) :=
  ∃ m : ℕ, (m : ℝ)*δ + |p v| ≤ H ∧ D.Close B (2*H+1+m) v

def reset (v : D.V) := if D.erase B H δ p v then 0 else p v

structure Trimmed : Prop where
  odd : D.Odd q
  range : ∀ v, |q v| ≤ H
  vanishes : ∀ j, D.touches B (2*H) (D.block j) → D.value j q = 0
  agrees : ∀ j, ¬ D.touches B (reach H δ) (D.block j) → D.value j q = D.value j p
  lower : ∀ j, δ ≤ D.value j p → 0 ≤ D.value j q
  upper : ∀ j, D.value j p ≤ -δ → D.value j q ≤ 0

end Atlas

def Reset : Prop :=
  ∀ {n H : ℕ} (D : Atlas n) (B : Finset D.V) (δ : ℝ) (p : D.V → ℝ),
    D.Local → D.G.Stable B → 0 < δ → D.Odd p → (∀ v, |p v| ≤ H) →
      D.Trimmed B H δ p (D.reset B H δ p)

def Individual : Prop :=
  ∀ {n H : ℕ} (D : Atlas n) (B : Finset D.V) (F : Finset (Fin n)) (δ : ℝ)
    (x : Fin n → ℝ) (p q : D.V → ℝ),
    D.Local → D.Clean F → 0 < δ → Interior F δ x → D.Realizes x p → D.Trimmed B H δ p q →
      D.Passes 0 (fun i ↦ if i ∈ F \ D.zone B (2*H) then room H else 0) q

def LocalChange : Prop :=
  ∀ {n k H : ℕ} (D : Atlas n) (U : Matrix (Fin k) (Fin n) ℤ)
    (B : Finset D.V) (F : Finset (Fin n)) (δ : ℝ),
    D.Valid → D.Clean F → D.Presents U F → D.Bounded F H → D.G.Stable B → 0 < δ →
      Modify U F (F \ D.zone B (2*H)) (D.zone B (reach H δ)) δ (room H)

def ZoneOverlap : Prop :=
  ∀ {n t b : ℕ} (D : Atlas n) (r : ℕ) (B : Fin t → Finset D.V),
    D.Local → (∀ i, D.G.Stable (B i)) →
    (∀ v, (univ.filter fun i ↦ ∃ w ∈ B i, D.G.Near univ (r+1) v w).card ≤ b) →
      Overlap (fun i ↦ D.zone (B i) r) b

end GroupOptimization.GeneralDeltaIP.Terrain
