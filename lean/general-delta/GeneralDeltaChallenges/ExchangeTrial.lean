import GeneralDeltaChallenges.ExchangeLabels

/-! # Thinning a pinned trial without losing the other injection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

open PotentialTable TableCut Mark Switch

variable {T : Relations.Rel F V} {A B : Set V} {Y : Set W} {own : V → W}

def trial (T : Relations.Rel F V) (A B : Set V) :=
  ∃ H : Set F, let U := Block.center T (Sum.inl '' H)
               finrank (ZMod 2) U = A.ncard ∧ Spans U (Sum.inr '' A) ∧ Spans U (Sum.inr '' B)

def ThinTrial : Prop :=
  ∀ {F V : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
    (A C H : Set (F ⊕ V)) (B : Set V) (m : ℕ),
    Faithful T → A.ncard = m → C ⊆ Sum.inr '' B → Shows T (physical F V) A C m H →
      ∀ Y : Set V, Sum.inr '' Y ⊆ A → trial T Y B

def ColorTrials : Prop :=
  ∀ {F V W J : Type} [Fintype F] [Fintype V] [Fintype J] (T : Relations.Rel F V)
    (own : V → W) (X : Set W) (B : Set V) (near : W → W → Prop) (c : W → J) (m : ℕ),
    Faithful T → (∀ P Q, near P Q → c P = c Q → P = Q) →
    (∀ Y : Set V, Y ⊆ own ⁻¹' X → Apart own near Y → trial T Y B → Y.ncard ≤ m) →
      PortCut.RankTest T own X B (Fintype.card J * m)

end GroupOptimization.GeneralDeltaIP.PathExchange
