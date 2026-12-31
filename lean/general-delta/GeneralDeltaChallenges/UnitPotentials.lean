import GeneralDeltaChallenges.Potential
import GeneralDeltaChallenges.PositivePacking

/-!
# Height and diameter on a union of parts

On the retained coordinates the all-ones vector is a word. Every
potential reading outside the regular core is consequently one. A
bound on the number of disjoint words controls both the height and
the number of positive local maxima.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Finset
open scoped Classical

namespace Wiring

variable {V : Type} {N : ℕ} (D : Wiring V N) (B : Finset (Fin N)) (p : V → ℝ)

def UnitLevels : Prop :=
  D.Odd p ∧ (∀ v, ∃ z : ℤ, p v = z) ∧ ∀ i, i ∉ B → D.read p i = 1

def Peak (v : V) : Prop := 0 < p v ∧ ∀ w, ¬ D.Arc v w

def peaks [Fintype V] : Finset V := univ.filter (D.Peak p)

end Wiring

def UnitHeight : Prop :=
  ∀ {N h c A : ℕ} {V : Type} [Fintype V] (D : Wiring V N)
    (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)) (p : V → ℝ),
    D.Represents T B → D.Grounded A → D.UnitLevels B p → PackLimit T univ c →
    ∀ v, |p v| ≤ c

def UnitPeaks : Prop :=
  ∀ {N h c A : ℕ} {V : Type} [Fintype V] (D : Wiring V N)
    (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)) (p : V → ℝ),
    D.Represents T B → D.Grounded A → D.UnitLevels B p → PackLimit T univ c →
    (D.peaks p).card ≤ c

def PeakCover : Prop :=
  ∀ {N c A : ℕ} {V : Type} [Fintype V] (D : Wiring V N)
    (B : Finset (Fin N)) (p : V → ℝ), D.Core B → D.Grounded A → D.UnitLevels B p →
    (∀ v, |p v| ≤ c) → (D.peaks p).card ≤ c →
    ∃ C : Finset V, C.card ≤ 2*c ∧
      ∀ v, D.rev v ≠ v → ∃ x ∈ C, D.graph.Near univ (c+1) v x

def MirrorDiameter : Prop :=
  ∀ r m : ℕ, ∃ K : ℕ, ∀ {V : Type} [Fintype V] (G : Mirror V) (C : Finset V),
    C.card ≤ m → (∀ v, G.rev v ≠ v → ∃ x ∈ C, G.Near univ r v x) →
    ∀ n u v, G.Walk univ n u v → G.Near univ K u v

def UnitRadius : Prop :=
  ∀ c, ∃ R K : ℕ, ∀ {N h A : ℕ} {V : Type} [Fintype V] (D : Wiring V N)
    (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)),
    D.Represents T B → D.Grounded A → T *ᵥ (1 : Fin N → ℤ) = 0 → PackLimit T univ c →
    D.Grounded R ∧ (D.graph.Bad univ → D.graph.Short univ K)

end GroupOptimization.GeneralDeltaIP.Gain
