import GeneralDeltaChallenges.RegularSearch
import GeneralDeltaChallenges.RecoverTerminal
import GeneralDeltaChallenges.BitPrograms

/-! # Least-order separations after an unsuccessful search -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode Binary
open scoped Classical

variable {n : ℕ}

def small (U : Space n) (S : Finset (Fin n)) :=
  order U S ≤ 2 ∧ 2^(order U S) ≤ S.card ∧ 2^(order U S) ≤ Sᶜ.card

def least (U : Space n) (S : Finset (Fin n)) :=
  small U S ∧ ∀ T, small U T → order U S ≤ order U T

def MinCut : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n : Ω → ℕ} {A : ∀ i, Mat (n i)},
    BitData src (fun i ↦ SignTable.source (A i)) →
    BitRun src (fun i y ↦
      ((¬ ∃ S, small (space (A i)) S) ∧ y = noResult) ∨
      ∃ S, least (space (A i)) S ∧ y = withResult (.mask S))

def MinTransfer : Prop :=
  ∀ {n b : ℕ} {U W : Space n}, stuck U b → Regular W → codimSum U W ≤ b+1 →
    (∀ S, (small U S ↔ small W S) ∧
      (small U S → order U S = order W S ∧ (same U W S ∨ same U W Sᶜ)) ∧
      (least U S ↔ least W S)) ∧
    ((¬ ∃ S, small U S) → either U (b+1))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
