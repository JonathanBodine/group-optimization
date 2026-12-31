import GeneralDeltaChallenges.PortCutRefine
import GeneralDeltaChallenges.PerimeterWindow

/-! # The rank test along one subdivided link and its union over a small set -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Replication
open BoxGrid Subdivision Tracks Wall Perimeter

variable {F H : Type} {r x y n s k h b : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Mark D)} {q : F → H} {t : F → H × Bool}
    {B C X Y : Set (Site r)} {o : Site r}

def square (r x y n : ℕ) : Set (Site r) :=
  {P | x ≤ col P ∧ col P < x + n ∧ y ≤ row P ∧ row P < y + n}

def room (r x y n : ℕ) :=
  10 ≤ x ∧ x + n + 10 ≤ 2*r ∧ 10 ≤ y ∧ y + n + 10 ≤ r

def internalMarks (D : Link r → ℕ) (e : Link r) : Set (Mark D) :=
  Set.range (fun j : Fin (D e) ↦ Sum.inr ⟨e,j⟩)

/-- The outer side is a multiple of four. No convention for rounding is needed. -/
def PathTest (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (h : ℕ) :=
  ∀ x y n, 1 ≤ n → room r x y (4*n) → square r x y (4*n) ⊆ window r →
    ∀ e : Link r, lo r e ∉ square r x y (4*n) → hi r e ∉ square r x y (4*n) →
      RankTest T (owner D) (square r (x+n) (y+n) (2*n)) (internalMarks D e) h

def joint (k h : ℕ) := k * 3 * (h + 1)

def JoinPaths : Prop :=
  ∀ {F : Type} [Fintype F] (r k h : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (B X : Set (Site r)),
    Spans T (physical F (Mark D)) → B.ncard ≤ k →
    (∀ e : Link r, lo r e ∈ B → RankTest T (owner D) X (internalMarks D e) h) →
      RankTest T (owner D) X (owner D ⁻¹' B) (joint k h)

def GroupTest : Prop :=
  ∀ {F : Type} [Fintype F] (r k h x y n : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (B : Set (Site r)),
    Spans T (physical F (Mark D)) → B.ncard ≤ k → 1 ≤ n →
    room r x y (4*n) → square r x y (4*n) ⊆ window r →
    (∀ P ∈ B, ∀ Q ∈ square r x y (4*n), ¬ far 1 P Q) → PathTest D T h →
      RankTest T (owner D) (square r (x+n) (y+n) (2*n)) (owner D ⁻¹' B) (joint k h)

end GroupOptimization.GeneralDeltaIP.PortCut
