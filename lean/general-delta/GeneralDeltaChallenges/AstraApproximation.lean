import GeneralDeltaChallenges.AstraRecovery
import GeneralDeltaChallenges.AstraDefect
import GeneralDeltaChallenges.TerminalProduct

/-! # Theorem B and Corollary 3.2. A linear packing bound and a quadratic error bound. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)


/-- A sheet in the output array. A coordinate refers to the full list of
columns of its factor, in increasing order. Edge columns are represented
as singleton blocks without private rows. Using no separate edge columns
is allowed in edge form. The stronger local rank bound in Frame.Valid
holds even before restricting to the private kernel. -/
def sheet {n m : ℕ} (X : Finset (Fin n)) (p : Bool) (F : Frame m) :=
  Value.pair (.mask X) (.pair (.bit p) F.encode)

/-- Coordinate direct sums, with a shared accounting of the packing numbers
and the log minor bounds. All vertex sets of different factors are disjoint
copies. The map e records the original labels of a subproblem. Reading
the array needs no tree as an auxiliary input. -/
inductive Factors {n : ℕ} (out : Fin n → Value) :
    ∀ {m : ℕ}, (Fin m → Fin n) → ℕ → Rational m → Prop
  | empty {e : Fin 0 → Fin n} (R : Rational 0) : Factors out e 0 R
  | one {m q : ℕ} {e : Fin m → Fin n} (p : Bool) (F : Frame m)
      (ordered : StrictMono e) (valid : F.Valid q) (cap : Cap.rho F.space ≤ 2^q)
      (dyadic : ThreeRead.dyadic F.space)
      (encoded : ∀ i, out (e i) = sheet (univ.image e) p F) :
      Factors out e q (polar p F.space)
  | sum {m a b : ℕ} {e : Fin m → Fin n} (X : Finset (Fin m))
      {U : Rational X.card} {V : Rational Xᶜ.card}
      (left : Factors out (e ∘ (X.orderEmbOfFin rfl)) a U)
      (right : Factors out (e ∘ (Xᶜ.orderEmbOfFin rfl)) b V) :
      Factors out e (a+b) (assemble X U V)

def answer {n : ℕ} (L : Rational n) (K : ℕ) (y : Value) :=
  ∃ (R : Rational n) (q : ℕ) (out : Fin n → Value),
    distance L R ≤ K^2 ∧ Cap.rho R ≤ 2^K ∧ ThreeRead.dyadic R ∧
      q ≤ K ∧ Factors out id q R ∧ y = .vec n out

def beta {n : ℕ} (L : Rational n) (V : Space n) :=
  distance (modTwo L) V + Nat.log 2 (Cap.rho L)

structure Request where
  n : ℕ
  r : ℕ
  a : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  T : Matrix (Fin a) (Fin n) ℤ
  tu : T.IsTotallyUnimodular

namespace Request

def src (u : Request) := Value.pair (RecoverRegular.capSource u.H) (.integerMatrix u.T)
def dim (u : Request) := u.n + u.r + u.a
def L (u : Request) := Cap.rowSpace u.H
def V (u : Request) := Binary.rowSpace u.T
def accept (c : ℕ) (u : Request) := answer u.L (c * beta u.L u.V)

end Request

def UniformAt (c : ℕ) : Prop :=
  BitRun Request.src (Request.accept c) ∧
  ∀ D : ℕ, 1 ≤ D → ∃ (q : ICode) (d b : ℕ), ∀ u : Request, Cap.rho u.L ≤ D →
    Runs q d b u.dim u.src (Request.accept c u)

def Approximation : Prop := ∃ c : ℕ, 0 < c ∧ UniformAt c

def BoundedApproximation : Prop :=
  ∀ c : ℕ, 0 < c → UniformAt c → ∀ D C : ℕ, 1 ≤ D → NearAt D C →
    ∃ (q : ICode) (d b : ℕ), ∀ {n r : ℕ} (H : Matrix (Fin r) (Fin n) ℤ),
      Cap.rho (Cap.rowSpace H) ≤ D → Runs q d b (r+n) (RecoverRegular.capSource H)
        (answer (Cap.rowSpace H) (c * (C + Nat.log 2 D)))

end GroupOptimization.GeneralDeltaIP.Astra.Approx
