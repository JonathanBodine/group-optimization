import GeneralDeltaChallenges.Cap
import Challenges.GroupConstrainedIP.Minimizer

/-!
# Integer row lattices and the residual group

Mathematical part of fact 8eb034986983d9e2(2). A basis change in the row
lattice separates rational equations from an integral congruence. The
statement uses the original row labels and includes zero columns.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Lattice

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {m n : ℕ}

/-- Rows of `J` are an integer basis of the rows of `C`. The two identities
give both inclusions of lattices, since they imply `J = L * C`. -/
structure Factorization (C : Matrix (Fin m) (Fin n) ℤ) where
  J : Matrix (Fin n) (Fin n) ℤ
  T : Matrix (Fin m) (Fin n) ℤ
  L : Matrix (Fin n) (Fin m) ℤ
  product : C = T * J
  leftInv : L * T = 1
  nonsingular : J.det ≠ 0

/-- Rational equations on the row values of `C`. -/
def equations (C : Matrix (Fin m) (Fin n) ℤ) : Submodule ℚ (Fin m → ℚ) :=
  LinearMap.ker (C.map (Int.castRingHom ℚ))ᵀ.mulVecLin

namespace Factorization

variable {C : Matrix (Fin m) (Fin n) ℤ} (F : Factorization C)

/-- Congruence classes of integer vectors modulo the columns of `J`. -/
abbrev Residue := (Fin n → ℤ) ⧸ LinearMap.range F.J.mulVecLin

/-- Each word is tested by the class of its coordinates under the left inverse. -/
def groupMap : (Fin m → ℤ) →ₗ[ℤ] F.Residue :=
  (LinearMap.range F.J.mulVecLin).mkQ.comp F.L.mulVecLin

end Factorization

/-- Exact reduction of membership, including the actual gcd and the reduced cap.
No complexity or entry-length claim is included. -/
def ExactReduction : Prop :=
  ∀ {m n Δ : ℕ} (C : Matrix (Fin m) (Fin n) ℤ),
    (C.map (Int.castRingHom ℚ)).rank = n →
    (∀ I : Fin n → Fin m, (C.submatrix I id).det.natAbs ≤ Δ) →
    let g := Cap.content Cᵀ
    0 < g ∧ g ≤ Δ ∧
    ∃ (F : Factorization C) (H : Matrix (Fin (m - n)) (Fin m) ℤ),
      F.J.det.natAbs = g ∧ Cap.content F.Tᵀ = 1 ∧
      (∀ I : Fin n → Fin m, (F.T.submatrix I id).det.natAbs ≤ Δ / g) ∧
      Cap.Presents H (equations C) ∧ (∀ I, Cap.normalized H I ≤ Δ / g) ∧
      Finite F.Residue ∧ Nat.card F.Residue = g ∧
      ∀ z : Fin m → ℤ, (∃! v : Fin n → ℤ, C *ᵥ v = z) ↔ H *ᵥ z = 0 ∧ F.groupMap z = 0

/-- A numbered group representing the quotient by the columns of `J`.
The labels are classes of the unit vectors and the target is zero. -/
def IsTable (J : Matrix (Fin n) (Fin n) ℤ) (R : Labelling.{0} n) : Prop :=
  R.m = J.det.natAbs ∧ R.r = 0 ∧ Function.Surjective (IP.evaluate R.γ) ∧
    ∀ w, IP.evaluate R.γ w = 0 ↔ ∃ v, J *ᵥ v = w

/-- The indexed table construction of Paper II, Lemma 11.1, with trivial
initial labels. Only this step has an algorithmic claim here. The program
receives the square basis, the singleton table and a determinant bound. -/
def TableProgram : Prop :=
  ∃ (q : ICode) (d e : ℕ), ∀ (D n : ℕ) (S : Labelling.{0} n) [Subsingleton S.G]
      (J : Matrix (Fin n) (Fin n) ℤ), J.det ≠ 0 → J.det.natAbs ≤ D →
    let input := Value.pair (.pair S.input (.integerMatrix J)) (.idx D)
    Runs q d e (n + S.m + D) input fun out ↦
      ∃ R : Labelling.{0} n, out = withResult R.input ∧ IsTable J R

end GroupOptimization.GeneralDeltaIP.Lattice
