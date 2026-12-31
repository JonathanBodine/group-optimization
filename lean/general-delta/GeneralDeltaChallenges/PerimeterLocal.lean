import GeneralDeltaChallenges.PerimeterMetric
import GeneralDeltaChallenges.TableLabels

/-! # Localizing the summands meeting the middle of a wall -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open Replication PotentialTable TableRegion

variable {F H : Type} {T : Relations.Rel F (Mark D)} {q : F → H} {B' : Set (Site r)}

def middle (r : ℕ) := {P : Site r | inside P (r/4)} ∪ center r

def Active (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (j : H) (P : Site r) :=
  ∃ v : Mark D, owner D v = P ∧ meets T q j v

def LocalParts (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) (q : F → H)
    (B : Set (Site r)) (k : ℕ) :=
  Supports T q ∧
    ∀ j, (∃ P ∈ middle r, P ∉ B ∧ Active D T q j P) →
      ∀ P Q, P ∉ B → Q ∉ B → Active D T q j P → Active D T q j Q → far k P Q

def TrimCorners : Prop :=
  ∀ {F H : Type} (r h : ℕ) (D : Link r → ℕ) (T : Relations.Rel F (Mark D))
    (q : F → H) (B : Set (Site r)), 10*(spacing h+1) ≤ r →
    Localized T q (owner D) (usable r h) (deep r h) (far (spacing h)) B →
      LocalParts D T q (B ∪ (usable r h)ᶜ) (2 * spacing h)

def wallSpace [Fintype F] (D : Link r → ℕ) (T : Relations.Rel F (Mark D)) :=
  display (source (lo r) D) (target (hi r) D) T

def Near [Fintype F] (D : Link r → ℕ) (U : Relations.Rel F (Steps D)) (k b : ℕ) :=
  ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F (Mark D)) (q : F → H) (B : Set (Site r)),
    Faithful T ∧ EvenMarks T ∧ B.ncard ≤ k ∧ distance U (wallSpace D T) ≤ b ∧
    LocalParts D T q B k

def First : Prop :=
  ∀ m, ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 4 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ (D : Link r → ℕ) {F : Type} [Fintype F] (U : Relations.Rel F (Steps D)),
      U.map (marks F (Steps D)) = paths (ZMod 2) (lo r) (hi r) D →
      ¬ HasMinor U (Clique.gradient m) → Near D U k b

def Labelled : Prop :=
  ∀ m, ∃ k b r₀ : ℕ, 1 ≤ k ∧ 1 ≤ b ∧ 4 ≤ r₀ ∧
    ∀ r, r₀ ≤ r → ∀ {E : Type} [Fintype E] (U : Space E),
      WallOn U r → ¬ HasMinor U (Clique.gradient m) →
      ∃ (D : Link r → ℕ) (F : Type) (_ : Fintype F) (e : F ⊕ Steps D ≃ E),
        (copies U e).map (marks F (Steps D)) = paths (ZMod 2) (lo r) (hi r) D ∧
        Near D (copies U e) k b

end GroupOptimization.GeneralDeltaIP.Perimeter
