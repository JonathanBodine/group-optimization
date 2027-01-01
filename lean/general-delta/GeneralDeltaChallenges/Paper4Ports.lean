import GeneralDeltaChallenges.PortProgram
import GeneralDeltaChallenges.PortConnected
import GeneralDeltaChallenges.PortExport

/-! # The connected port blocks of Lemmas 4.8 and 4.9

An absent channel has zero reading and zero public column. The three
constructors of `PortMinor.Given` handle zero, one and two channels.
For one channel we ask only for total unimodularity on physical columns.
The identity chart contracts the matching of private rows to pivots, so
`PortSign.spans` tests connectivity of the bipartite support graph.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S4

open PortSign PortMinor Matrix
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

def Connected {E : Type} {p : ℕ} (T : Matrix (Fin p) E ℤ) : Prop :=
  ∃ J, T.submatrix id J = 1 ∧ PortSign.spans T J

/-- Lemma 4.8. The primary and secondary rows are padded by zero when
absent. The output mask specifies exactly the coordinates negated in
both spaces. The reading rows need not vanish on the identity basis. -/
def SimultaneousSigns : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ {n p u v : ℕ} (T : Matrix (Fin p) (Fin n) ℤ)
    (a b : Fin n → ℤ) (Q : Matrix (Fin u) (Fin n) ℤ) (P : Matrix (Fin v) (Fin n) ℤ),
    Given T a b (0 : Fin 0 → ℚ) 0 → Connected T →
    Cap.rho (Cap.rowSpace Q) = 1 → Cap.rho (Cap.rowSpace P) = 1 →
    Cap.rowSpace Q ≤ Cap.rowSpace P →
    Saturation.modTwo (Cap.rowSpace T) = Saturation.modTwo (Cap.rowSpace Q) →
    Saturation.modTwo (Cap.rowSpace (twin T a b)) = Saturation.modTwo (Cap.rowSpace P) →
    Runs q d e (n + p + u + v) (request T a b Q P) (fun y ↦
      ∃ X, Matches X (Cap.rowSpace T) (Cap.rowSpace Q) ∧
        Matches X (Cap.rowSpace (twin T a b)) (Cap.rowSpace P) ∧ y = .mask X.toFinset)

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

/-- Public coefficients before adding the sum columns. -/
def original (P : Parts E p t) (C : Matrix (Fin t) Y ℚ) :=
  (compact P C).submatrix id (Sum.map (fun j : I × Fin 2 ↦ (j.1,j.2.castSucc)) id)

/-- Lemma 4.9. Coefficients may even be rational. In the compact
matrix, a missing or single channel contributes zero or repeated
columns, leaving both the permitted images and nonzero minors unchanged. -/
def Substitution : Prop :=
  ∀ {I Y : Type} [Fintype Y] [Fintype I] [DecidableEq I]
    {E : I → Type} [∀ i, Fintype (E i)] {p : I → ℕ} {t : ℕ}
    (P : Parts E p t) (C : Matrix (Fin t) Y ℚ),
    (∀ i, Given (P i).T (P i).a (P i).b (P i).u (P i).v ∧ Connected (P i).T) →
    LinearIndependent ℚ (original P C).row →
      (∀ z : Labels E Y → ℤ, Circuits.Circuit (Circuits.null (privateMat P Y)) z →
        permits (Set.range (compact P C).col) (readingMat P C *ᵥ (fun j ↦ (z j : ℚ)))) ∧
      LinearIndependent ℚ (expanded P C).row ∧
      Schur.magnitudes (expanded P C) = Schur.magnitudes (compact P C) ∧
      Cap.rho (Display.space (expanded P C)) = Cap.rho (Display.space (compact P C))

end GroupOptimization.GeneralDeltaIP.Paper.S4
