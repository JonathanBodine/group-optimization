import Challenges.GroupConstrainedIP.GainGraphs

/-!
# Hitting marked cycles by a bounded vertex set

The graphic case of 7ad1f34543c455c8. The first gain records the
residue and the second records the mark. The deletion bound depends
only on the group order bound and the marking prime.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open GainGraphs

def MarkedGraph : Prop :=
  ∀ g p : ℕ, p.Prime → ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ g →
      p.Coprime (Fintype.card G) →
      ∀ {V E : Type} [Fintype V] [Fintype E] (D : GainMultidigraph V E (G × ZMod p)),
        (∀ P : CyclePacking D, P.totalGain.1 = 0 → P.totalGain.2 = 0) →
        ∃ X : Finset V, X.card ≤ b ∧
          (∀ C : SimpleCycle D, C.gain.2 ≠ 0 → ∃ v ∈ X, v ∈ C.verts) ∧
          (∀ P : CyclePacking D, P.totalGain.2 ≠ 0 →
            ∃ C ∈ P.cycles, ∃ v ∈ X, v ∈ C.verts) ∧
          ∀ P : CyclePacking (D.deleteVerts X), P.totalGain.2 = 0

end GroupOptimization.GeneralDeltaIP.Gain
