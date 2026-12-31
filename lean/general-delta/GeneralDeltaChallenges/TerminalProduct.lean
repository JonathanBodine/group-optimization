import GeneralDeltaChallenges.TerminalFrame
import GeneralDeltaChallenges.TerminalStrong

/-! # A direct sum of explicitly presented signed stacks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Finset Matrix Module Function
open Binary PortMinor PortMap DisplayTree Gain.Reading GroupOptimization.GeneralDeltaIP.Flow
open PortLinks Shore
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP

variable {n t q f : ℕ}

def reported (q : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ (p : Bool) (F : Frame n) (z : Value), F.Valid q ∧ polar p L = F.space ∧
    Shore.supplied q n F.space z ∧ y = .pair (.bit p) (.pair F.encode z)

def Report : Prop := ∀ q, Process (Shore.signed q) (reported q)

/-- Each summand has its own site set. The two child budgets add, since
a negative cycle stays in one summand. The last payload is auxiliary. -/
inductive Witness : ℕ → ∀ n, Rational n → Value → Prop
  | empty {n q : ℕ} {L : Rational n} (zero : n = 0) : Witness q n L noResult
  | single {n q : ℕ} (p : Bool) (F : Frame n) (z : Value) (ok : F.Valid q) :
      Witness q n (polar p F.space) (.pair (.bit false) (.pair (.bit p) (.pair F.encode z)))
  | join {n q r : ℕ} (X : Finset (Fin n)) {U : Rational X.card} {V : Rational Xᶜ.card}
      {u v : Value} (left : Witness q _ U u) (right : Witness r _ V v) :
      Witness (q+r) n (DisplayTree.assemble X U V) (combine X u v)

def TotalBudget : Prop :=
  ∀ q h n L y, products (reported q) h n L y → Witness (2^h*q) n L y

def specification (K : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, distance L R ≤ K ∧ Cap.rho R ≤ 2^K ∧ ThreeRead.dyadic R ∧
    ∃ k ≤ K, Witness k n R y

def limit (t h : ℕ) := max (total t h) (2^h * qBound t)

def found (t h : ℕ) : Gain.Encoding := fun n L y ↦
  ∃ R, products (reported (qBound t)) h n R y ∧ codimSum L R ≤ total t h ∧
    Cap.rho R ≤ 2^(2^h * qBound t) ∧ ThreeRead.dyadic R

def Finish : Prop :=
  ∀ t h n L y, found t h n L y → specification (limit t h) n L y

def Find : Prop :=
  ∀ D a, Gain.ConvertAt (Gain.closeDisplay a) (found (level D a) (level D a)) D

def Compare : Prop :=
  ∀ D a, ∃ K, Strong D a (specification K)

def Uniform : Prop :=
  ∀ D : ℕ, 1 ≤ D → ∃ (K : ℕ) (q : ICode) (d e : ℕ),
    ∀ {r n : ℕ} (H : Matrix (Fin r) (Fin n) ℤ), Cap.rho (Cap.rowSpace H) ≤ D →
    Runs q d e (r+n) (RecoverRegular.capSource H) (specification K n (Cap.rowSpace H))

def Route : Prop :=
  (∀ D, 4 ≤ D → ∀ a, Gain.BasePricingAt (found (level D a) (level D a)) D D) →
    GeneralDelta ∧ (∀ D : ℕ, 1 ≤ D → ReplayableAt D) ∧ (∀ D, FractionalAt D)

end GroupOptimization.GeneralDeltaIP.Terminals
