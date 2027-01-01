import GeneralDeltaChallenges.Paper1Modulus
import GeneralDeltaChallenges.TerminalProduct
import GeneralDeltaChallenges.Panels

/-! # Theorem 1.5, decomposition and pricing certificate

A localized system has coordinates x = ℓ′ + y. Its equation basis H
presents L⊥ and its cost vector c may already have been shortened.
The output includes the comparison equations T (so U = ker T), the
signed decomposition of the equation space, the two complementary
matrices P,W and one record for each branch. A zero tag discards an
empty branch. A positive tag gives the actual slice and the full
least-modulus answer, including the transcript.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S1

open Polyhedra IP Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

structure Source (n : ℕ) where
  p : ℕ
  H : Mat ℤ p n
  b : Vec ℤ p
  L : Labelling.{0} n
  u : Vec ℤ n
  c : Vec ℤ n
  Q : ℕ

namespace Source

variable {n h j r : ℕ} (S : Source n)

def input : Value :=
  .pair (.pair (.idx 1) (.rat 1)) (.pair (.pair (.integerMatrix S.H) (.integerVector S.b))
    (.pair S.L.input (.pair (.integerVector S.u) (.pair (.integerVector S.c) (.idx S.Q)))))

def feasible (y : Vec ℤ n) :=
  y ∈ Set.Icc 0 S.u ∧ S.H *ᵥ y = S.b ∧ Gain.label S.L.γ y = S.L.r

structure Valid (D g C : ℕ) : Prop where
  full : LinearIndependent ℚ (overQ S.H).row
  cap : Cap.rho (Cap.rowSpace S.H) ≤ D
  order : S.L.m ≤ g
  nonneg : 0 ≤ S.u
  small : ∀ i, S.u i ≤ ((C * (n+1) : ℕ) : ℤ)
  base : 2 ≤ S.Q
  width : ∀ i, S.u i < (S.Q : ℤ)

def slice (T : Mat ℤ h n) (W : Mat ℤ r n) (f : Vec ℤ h) (t : Vec ℤ r) : Slice :=
  ⟨⟨n,h,r,S.L,T,W,f,t,S.Q,.bit false⟩,S.u,Radix.offset S.Q S.c S.u,Radix.weights S.Q S.c⟩

def record (T : Mat ℤ h n) (P : Mat ℤ j n) (W : Mat ℤ r n)
    (M : ℕ) (s : Vec ℤ j) (out : Value) : Prop :=
  (out = noResult ∧ ¬ ∃ y, S.feasible y ∧ P *ᵥ y = s) ∨
  ∃ (f : Vec ℤ h) (t : Vec ℤ r) (a : Value),
    let I := S.slice T W f t
    out = withResult (.pair I.input a) ∧
    (∃ v : Vec ℚ n, overQ S.H *ᵥ v = intVec ℚ S.b ∧
      overQ P *ᵥ v = intVec ℚ s ∧ overQ T *ᵥ v = intVec ℚ f ∧ overQ W *ᵥ v = intVec ℚ t) ∧
    (∀ y, I.exact y ↔ S.feasible y ∧ P *ᵥ y = s) ∧
    I.refines S.c ∧ I.correct M a

def report (R L Z M : ℕ) (out : Value) : Prop :=
  ∃ (h j r : ℕ) (T : Mat ℤ h n) (P : Mat ℤ j n) (W : Mat ℤ r n) (z : Value)
    (l : ℕ) (s : Fin l → Vec ℤ j) (a : Fin l → Value),
    out = .pair (.pair (.integerMatrix T) z)
      (.pair (.pair (.integerMatrix P) (.integerMatrix W))
        (.pair (.integerMatrix (Matrix.of s)) (.vec l a))) ∧
    LinearIndependent ℚ (overQ T).row ∧
    Binary.distance (Binary.dual (Cap.rowSpace S.H)) (Binary.dual (Cap.rowSpace T)) ≤ R ∧
    Terminals.Witness Z n (Cap.rowSpace T) z ∧
    j ≤ R ∧ r ≤ R ∧ (∀ i k, |P i k| ≤ (L : ℤ)) ∧ (∀ i k, |W i k| ≤ (L : ℤ)) ∧
    (∀ y, S.feasible y → ∃! i, s i = P *ᵥ y) ∧
    ∀ i, S.record T P W M (s i) (a i)

end Source

namespace Box

variable (I : Box)

/-- The finite problem retains an optimizer or a point on an improving ray.
The coordinates of every localized feasible point are accounted for. -/
def localized (D g : ℕ) (x c : Vec ℤ I.N) (l : Vec ℤ I.N) (S : Source I.N) : Prop :=
  x - l ∈ Set.Icc 0 S.u ∧ 0 ≤ S.u ∧
    (∀ j, S.u j ≤ ((2 * (I.N+g) * D : ℕ) : ℤ)) ∧
    (∀ y, y ∈ Set.Icc 0 S.u → Within I.lower I.upper (l + y)) ∧
    Binary.dual (Cap.rowSpace S.H) = I.space ∧
    S.L = ⟨I.L.m,I.L.G,I.L.add,I.L.e,I.L.γ,I.L.r - evaluate I.L.γ l⟩ ∧
    (∀ y, S.feasible y ↔ y ∈ Set.Icc 0 S.u ∧ I.Feasible (l + y)) ∧
    (∀ y w, y ∈ Set.Icc 0 S.u → w ∈ Set.Icc 0 S.u →
      c ⬝ᵥ (l + y) < c ⬝ᵥ (l + w) → S.c ⬝ᵥ y < S.c ⬝ᵥ w)

def certificate (D g R L Z M : ℕ) (x c : Vec ℤ I.N) (v : Value) : Prop :=
  ∃ (l : Vec ℤ I.N) (S : Source I.N) (a : Value),
    v = .pair (.integerVector l) (.pair S.input a) ∧ I.localized D g x c l S ∧
      S.Q = 2 + ∑ i, (S.u i).toNat ∧ S.report R L Z M a

def combined (D g R L Z M : ℕ) (out : Value) : Prop :=
  ∃ (a : Answer I.N) (v : Value), out = .pair (.ipAnswer a) v ∧ I.Correct a ∧
    match a with
    | .infeasible => v = noResult
    | .optimal y => I.certificate D g R L Z M y I.c v
    | .unbounded y _ => I.certificate D g R L Z M y I.c v

end Box

/-- Theorem 1.5. All dimensions of W and bounds on its entries are fixed
before g. The polynomial time bound depends only on D,g and the dimension.
No instance supplies a modulus bound. -/
def BoxAndPricing : Prop :=
  BoxSolver ∧ Slice.LeastModulus ∧
  ∀ D : ℕ, 1 ≤ D → ∃ R L Z : ℕ, ∀ g : ℕ, 1 ≤ g →
    ∃ (M : ℕ) (q : ICode) (d e : ℕ), ∀ I : Box, I.Promised D g →
      Runs q d e I.N I.input (I.combined D g R L Z M)

end GroupOptimization.GeneralDeltaIP.Paper.S1
