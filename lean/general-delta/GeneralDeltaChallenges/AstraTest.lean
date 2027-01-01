import GeneralDeltaChallenges.Paper4Ports

/-! # Lemma 10.6. The terminal test with rational bottom rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortMinor PortSign Schur

variable {E F R : Type} {r m : ℕ}

abbrev Marker (r : ℕ) := Fin r ⊕ Fin (r-1)

def J (r : ℕ) : Matrix (Fin r) (Marker r) ℚ :=
  fromCols 1 (of fun _ _ ↦ 1)

def extension (T : Matrix (Fin m) E ℚ) (A : Matrix (Fin r) E ℚ) :=
  fromBlocks T 0 A (J r)

/-- For a TU private chart the primitive circuit with a chosen
orientation has the unique rational normalization x(j) = 1.
Both orientations give the same test up to sign. -/
def Test : Prop :=
  ∀ {E : Type} [Fintype E] {r m : ℕ} (_hr : r ≤ 2)
    (T : Matrix (Fin m) E ℤ) (A : Matrix (Fin r) E ℚ) (I : Fin m → E),
    T.IsTotallyUnimodular → T.submatrix id I = 1 → A.submatrix id I = 0 →
    ((extension (rat T) A).IsTotallyUnimodular ↔
      ∀ x, atom (dependencies (rat T)) x → ∀ j, x j = 1 →
        permits (Set.range (J r).col) (A *ᵥ x))

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Terminal
