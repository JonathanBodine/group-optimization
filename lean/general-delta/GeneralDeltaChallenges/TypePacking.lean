import GeneralDeltaChallenges.FlowPacking

/-!
# Packing on a bounded number of column types

Each allowed label has one type. An admissible support may be replaced
by any other allowed support containing the same types. A bounded
packing then forces every admissible support to use a rare type.
-/

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Gain

def TypeCover : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {c k : ℕ} (τ : V → Fin c)
    (F : Finset V) (P : Finset V → Prop), Limit P k →
    (∀ S, P S → S ⊆ F) →
    (∀ S, P S → ∀ R ⊆ F, S.image τ ⊆ R.image τ → P R) →
      ∃ Z ⊆ F, Z.card ≤ c * k ∧ ∀ S, P S → (Z ∩ S).Nonempty

def TypePacking : Prop :=
  ∀ {N h c k : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N))
    (τ : Fin N → Fin c), T.IsTotallyUnimodular → LinearIndependent ℚ (overQ T).row →
    (∀ i ∈ F, ∀ j ∈ F, τ i = τ j → T.col i = T.col j) →
    PackLimit T F k → Packed (PositiveWord T F) (c*k)

end GroupOptimization.GeneralDeltaIP.Packing
