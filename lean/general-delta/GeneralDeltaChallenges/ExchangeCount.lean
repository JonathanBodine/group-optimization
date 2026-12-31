import GeneralDeltaChallenges.ExchangeModel

/-! # A bound independent of the length of the exchanged path -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

open Switch PotentialTable

def Exchange : Prop :=
  ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F),
    copies L Sum.inr = paths ℚ a z D → Bypass a z f →
    AtPath D f (readings (source a D) (target z D) (dual L) H) →
      ∃ (J : Type) (_ : Fintype J) (C : J → Survive V D f → ℚ),
        Fintype.card J ≤ finrank ℚ (readings (source a D) (target z D) (dual L) H) + 1 ∧
        Neutral C ∧ HasMinor L
          (model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C) ∧
        ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) →
          oddAt (source a D) (target z D) (dual L) H (nodes V D f v) →
            detected C v ∧ (∑ j, C j v) = 0

def PathCount : Prop :=
  ∀ d p b : ℕ, ∃ h k : ℕ, ∀ {F E V : Type} [Fintype F] [Fintype E] [Fintype V]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ))
    (T : Relations.Rel F (Nodes V D)) (S : Set (Survive V D f)),
    rho L ≤ d → copies L Sum.inr = paths ℚ a z D →
    ¬ HasMinor (modTwo L) (Clique.gradient p) → Bypass a z f →
    Balanced (source a D) (target z D) T →
    distance (modTwo L) (display (source a D) (target z D) T) ≤ b →
    Sum.inl (a f) ∉ S → Sum.inl (z f) ∉ S →
    Mobile (source a (shorten D f)) (target z (shorten D f)) S h →
    trial T (nodes V D f '' S) (Set.range (internal V D f)) → S.ncard ≤ k

end GroupOptimization.GeneralDeltaIP.PathExchange
