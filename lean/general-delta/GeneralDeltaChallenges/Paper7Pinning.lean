import GeneralDeltaChallenges.Wings
import GeneralDeltaChallenges.Binary

/-! # Lemma 7.7, bounded zero-pinning

The `Wings` interface accepts the private TU blocks of Definition 4.1(ii),
with a native column treated as a singleton block without private rows.
A pair can be listed with either orientation. The lifted graph records
the sign of a link independently of its orientation. Its packing number
counts disjoint sign-stable sets admitting a walk to the opposite literal,
equivalently disjoint supports of negative cycles, including digons.

This stronger form needs neither the cap bound D nor row independence.
The conclusion measures the normalized cap of the pinned rational kernel.
-/

namespace GroupOptimization.GeneralDeltaIP.Paper.S7

open _root_.GroupOptimization.GeneralDeltaIP.Flow Finset Matrix

def ZeroPinning : Prop :=
  ∀ r p : ℕ, ∃ P₀ : ℕ, ∀ {N h k : ℕ} {I : Type} [Fintype I]
    (M : Matrix (Fin h) (Fin N) ℤ) (P : Matrix (Fin k) (Fin N) ℤ) (blocks : Wings I M P),
    (lift blocks.links).Pack univ p → M *ᵥ (1 : Fin N → ℤ) = 0 →
    P *ᵥ (1 : Fin N → ℤ) = 0 → JointLimit M P r →
      ∃ S : Finset (Fin N), S.card ≤ P₀ ∧
        Cap.rho (Binary.dual (Cap.rowSpace (Gain.restrictCols (univ \ S) M) ⊔
          Cap.rowSpace (Gain.restrictCols (univ \ S) P))) = 1

end GroupOptimization.GeneralDeltaIP.Paper.S7
