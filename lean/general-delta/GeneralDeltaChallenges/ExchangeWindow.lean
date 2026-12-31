import GeneralDeltaChallenges.ExchangeCount

/-! # Using a tested path whose ends lie outside the observed sites -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open Tracks Wall Perimeter PortCut

variable {r : ℕ} {D : Link r → ℕ} {l : Link r} {P Q : Site r}

open Switch PotentialTable

variable {T : Relations.Rel F (Mark D)} {Y X : Set (Site r)} {A : Set (Mark D)}

def radius (h : ℕ) := 8 * guarding h 0 + 1

def Reposition : Prop :=
  ∀ r h (D : Link r → ℕ) (l : Link r) (A : Set (Mark D)),
    (∀ v ∈ A, owner D v ∈ window r ∧ owner D v ≠ lo r l ∧ owner D v ≠ hi r l) →
    Apart (owner D) (far (radius h)) A → 1 < A.ncard →
      ∃ S : Set (Mark (shorten D l)), nodes (Site r) D l '' S = A ∧
        Sum.inl (lo r l) ∉ S ∧ Sum.inl (hi r l) ∉ S ∧
        Mobile (source (lo r) (shorten D l)) (target (hi r) (shorten D l)) S h

def WallBalance : Prop :=
  ∀ {F : Type} (r : ℕ) (D : Link r → ℕ) (_l : Link r) (T : Relations.Rel F (Mark D)),
    10 ≤ r → EvenMarks T → Balanced (source (lo r) D) (target (hi r) D) T

def InWindow : Prop :=
  ∀ d p b, ∃ k, ∀ {F : Type} [Fintype F] (r : ℕ) (D : Link r → ℕ)
    (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (T : Relations.Rel F (Mark D)),
    10 ≤ r → RationalWall.Input d p D L → Faithful T → EvenMarks T →
    distance (modTwo L) (wallSpace D T) ≤ b →
    ∀ (X : Set (Site r)) (l : Link r), X ⊆ window r → lo r l ∉ X → hi r l ∉ X →
      RankTest T (owner D) X (internalMarks D l) k

end GroupOptimization.GeneralDeltaIP.PathExchange
