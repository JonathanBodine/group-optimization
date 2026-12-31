import GeneralDeltaChallenges.CriticalCover

/-!
# Splitting along a finite chain of safe thresholds

An effective member has an effective restriction to a gap in the
chain. Within the gap, membership of each variable vertex is
unchanged. Short gaps are needed only where a critical vertex occurs.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset

namespace CutSystem

variable {I V G : Type} [DecidableEq V] [Fintype V] [Fintype I] [AddCommGroup G]
  (D : CutSystem I V G)

structure Barriers (F : Finset (Finset V)) : Prop where
  empty : ∅ ∈ F
  full : univ ∈ F
  chain : ∀ X ∈ F, ∀ Y ∈ F, X ⊆ Y ∨ Y ⊆ X
  safe : ∀ X ∈ F, D.Anchor X

def Gap (F : Finset (Finset V)) (X Y : Finset V) : Prop :=
  X ∈ F ∧ Y ∈ F ∧ X ⊆ Y ∧ ∀ E ∈ F, E ⊆ X ∨ Y ⊆ E

end CutSystem

def GapRestriction : Prop :=
  ∀ {G V I : Type} [AddCommGroup G] [Fintype V] [DecidableEq V] [Fintype I]
    (D : CutSystem I V G) (F : Finset (Finset V)), D.Barriers F →
    ∀ Z ∈ D.L, D.Effective Z →
      ∃ X Y, CutSystem.Gap F X Y ∧ ∃ U ∈ D.L, X ⊆ U ∧ U ⊆ Y ∧ D.Effective U ∧
        ∀ v ∈ Y \ X, v ∈ U ↔ v ∈ Z

def ShortGaps : Prop :=
  ∀ q L : ℕ, ∃ k : ℕ, ∃ B : ℝ, 0 < B ∧
    ∀ {G V I : Type} [AddCommGroup G] [Fintype G] [Fintype V] [DecidableEq V] [Fintype I],
      Fintype.card G ≤ q → ∀ D : CutSystem I V G, D.Test q →
      ∀ {H : Type} [Fintype H] (S : H → Finset V) (w : H → ℝ),
        (∀ i, S i ∈ D.L) → (∀ i, 0 ≤ w i) → D.Local S w L →
        ∃ F : Finset (Finset V), F.card ≤ k ∧ D.Barriers F ∧
          ∀ X Y, CutSystem.Gap F X Y → ∀ x y, D.Useful X Y x → D.Useful X Y y →
            cutDistance S w x y ≤ B

def GapReduction : Prop := CriticalCover → SafeThresholds → ShortGaps

def StripReduction : Prop := IntervalPins → GapRestriction → ShortGaps → CutPacking

end GroupOptimization.GeneralDeltaIP.Packing
