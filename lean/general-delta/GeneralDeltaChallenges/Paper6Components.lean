import GeneralDeltaChallenges.Paper6Signed
import GeneralDeltaChallenges.Replication

/-! # Theorem 6.1(2) with no component decomposition in the input

The connected components of the site graph give coordinate summands:
no private block can be incident to sites in different components.
A block with no site can stand alone. The promise below uses this
componentwise presentation, one summand through each coordinate, and
also allows mixed row and kernel orientations. The machine is given
only the basis and data of Problem 1.4. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6

open Matrix Polyhedra IP GroupSFM.Machine Binary GroupConstrainedIP
open scoped Classical

def Summand {N : ℕ} (L : Submodule ℚ (Vec ℚ N)) (S : Set (Fin N)) : Prop :=
  ∀ x ∈ L, S.indicator x ∈ L

def LocalCap (I : S1.Box) (D g : ℕ) : Prop :=
  LinearIndependent ℚ (overQ I.A).col ∧ I.L.m ≤ g ∧
  ∀ i, ∃ S : Set (Fin I.N), i ∈ S ∧ Summand I.space S ∧ Cap.AtMost (project I.space S) D

def SignedComponents (I : S1.Box) (s g : ℕ) : Prop :=
  LinearIndependent ℚ (overQ I.A).col ∧ I.L.m ≤ g ∧
  ∀ i, ∃ S : Set (Fin I.N), i ∈ S ∧ Summand I.space S ∧
    ∃ (n p : ℕ) (e : Fin n ≃ S) (B : Mat ℤ p n), Nonempty (SignedPresentation B s) ∧
      (Replication.copies (project I.space S) e = Cap.rowSpace B ∨
       Replication.copies (project I.space S) e = LinearMap.ker (overQ B).mulVecLin)

/-- In particular this allows the global cap to grow exponentially. -/
def LocalCapSolver : Prop :=
  ∀ D g : ℕ, 1 ≤ D → 1 ≤ g → ∃ (q : ICode) (d e : ℕ), ∀ I : S1.Box,
    LocalCap I D g → Solves q d e I.N I.input I.Correct

def SignedOracle : Prop :=
  ∀ s g : ℕ, 1 ≤ g → ∃ (q : ICode) (d e : ℕ), ∀ I : S1.Box,
    SignedComponents I s g → Solves q d e I.N I.input I.Correct

def LocalizationAndOracles : Prop := Localization ∧ SignedOracle

end GroupOptimization.GeneralDeltaIP.Paper.S6
