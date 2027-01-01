import GeneralDeltaChallenges.Paper4Ports

/-! # Substitution (10.7), nested lifts (10.8) and diagonal invariance (E.C) -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortSign PortMinor Binary Function Module
open Paper.S4

variable {E : Type} [Fintype E] {K R : Submodule ℚ (E → ℚ)}
  {v x y z d : E → ℚ} {f g : Form E} {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ}


def Substituted : Prop :=
  Substitution ∧ ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] {p : I → ℕ} {t : ℕ}
    (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, Given (P i).T (P i).a (P i).b (P i).u (P i).v ∧ Connected (P i).T) →
    ∀ z : Labels E Y → ℤ, Circuits.Circuit (Circuits.null (privateMat P Y)) z →
    ∀ i, (∀ j, z j ≠ 0 → own j = .inl i) →
      permits (Set.range (trio (P i).u (P i).v))
        (readingMat P C *ᵥ (fun j ↦ (z j : ℚ)))

def DiagonalInvariant : Prop :=
  ∀ {E : Type} [Fintype E] {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ},
    Given T a b (0 : Fin 0 → ℚ) 0 → Connected T →
    ∀ d : E → ℚ, (∀ x ∈ Cap.rowSpace T, d * x ∈ Cap.rowSpace (twin T a b)) →
      ∀ y ∈ Cap.rowSpace (twin T a b), d * y ∈ Cap.rowSpace (twin T a b)

def signData {n m r : ℕ} (T : Mat ℤ m n) (Q : Mat ℤ r n) :=
  Value.pair (.pair (.idx 1) (.rat 1))
    (.pair (.idx n) (.pair (.integerMatrix T) (.integerMatrix Q)))

/-- The program for the mask has no input specifying the second pair of spaces. -/
def NestedSigning : Prop :=
  (∀ {E : Type} [Fintype E] {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ},
    Given T a b (0 : Fin 0 → ℚ) 0 → Connected T →
    ∀ {Q P : Submodule ℚ (E → ℚ)}, Cap.rho Q = 1 → Cap.rho P = 1 → Q ≤ P →
      Saturation.modTwo (Cap.rowSpace T) = Saturation.modTwo Q →
      Saturation.modTwo (Cap.rowSpace (twin T a b)) = Saturation.modTwo P →
      (∃ X, Matches X (Cap.rowSpace T) Q) ∧ ∀ X, Matches X (Cap.rowSpace T) Q →
        Matches X (Cap.rowSpace (twin T a b)) P) ∧
  ∃ (q : ICode) (d e : ℕ), ∀ {n m r : ℕ} (T : Mat ℤ m n) (Q : Mat ℤ r n),
    Cap.rho (Cap.rowSpace T) = 1 → Cap.rho (Cap.rowSpace Q) = 1 →
    Saturation.modTwo (Cap.rowSpace T) = Saturation.modTwo (Cap.rowSpace Q) →
    Runs q d e (n + m + r) (signData T Q) (fun out ↦
      ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧ out = .mask X.toFinset)

end GroupOptimization.GeneralDeltaIP.Astra.Approx
