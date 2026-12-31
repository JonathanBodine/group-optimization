import GeneralDeltaChallenges.RegularEncoding
import GeneralDeltaChallenges.RegularSearch

/-! # Iterating compressions without accumulating errors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathTest BinaryCode Binary
open scoped Classical

variable {n : ℕ}

def saved (U : Space n) (h : ℕ) (D : Mat n) :=
  close U h D ∧ Covers 3 U (space D)

def lifts {n p : ℕ} (U : Space n) (b : ℕ) (B : Mat p) (M : Mat (n+p)) :=
  (regularCost U ≤ b → regularCost (space B) ≤ b) ∧
  ∀ (h : ℕ) (D : Mat p), saved (space B) h D → saved U h (back (n := n) M D)

def restored (U : Space n) (b h : ℕ) (v : Value) :=
  (¬ regularCost U ≤ b+1 ∧ v = noResult) ∨
    ∃ D, saved U (4*terminal (b+1) h) D ∧ v = withResult (matrix D)

def hop (U : Space n) (b h : ℕ) (y : Value) :=
  (∃ v, restored U b h v ∧ y = .pair (.bit true) v) ∨
  ∃ p < n, ∃ (B : Mat p) (M : Mat (n+p)), lifts U (b+1) B M ∧
    y = .pair (.bit false) (.pair (SignTable.source B) (matrix M))

def Hop (b h : ℕ) := ∃ (q : ICode) (d e : ℕ), ∀ {n : ℕ} (A : Mat n),
  Runs q d e n (SignTable.source A) (hop (space A) b h)

def HopOfSearch : Prop := ∀ b h, Search b h → Hop b h

def ChainLifts : Prop :=
  ∀ {n p k b : ℕ} {U : Space n} {B : Mat p} {C : Mat k} {M : Mat (n+p)} {N : Mat (p+k)},
    lifts U b B M → lifts (space B) b C N → lifts U b C (chain (n := n) (p := p) (k := k) M N)

def IterateHop : Prop := ∀ b h, Hop b h → At (b+1) (4 * terminal (b+1) h)

def RecoveryStep : Prop := ∀ b, At b (budget b) → At (b+1) (budget (b+1))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
