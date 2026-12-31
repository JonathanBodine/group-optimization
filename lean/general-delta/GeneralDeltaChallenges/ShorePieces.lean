import GeneralDeltaChallenges.ShoreRefine

/-! # Restrictions to a private component -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Shore

open Finset Matrix Module Function
open Binary PortMinor Saturation PortMap Replication DisplayTree
open PortChart (Bin)
open scoped Classical

variable {n : ℕ}

def subpiece (Q : Rational n) (A : Finset (Fin n)) :=
  stays Q ↑A ∧ PortSign.linked (dual (segment Q A false))

def Subblock : Prop :=
  ∀ {n : ℕ} (L : Rational n) (X : Finset (Fin n)) (A : Finset (Fin X.card)),
    let Y := A.image (X.orderEmbOfFin rfl)
    block (segment L X true) (segment L X false) →
    subpiece (segment L X true) A →
      PortChart.ready (segment L Y true) (segment L Y false) ∧
      ∃ d : Fin Y.card → Fin X.card, X.orderEmbOfFin rfl ∘ d = Y.orderEmbOfFin rfl ∧
        modTwo (segment L Y true) = copies (modTwo (segment L X true)) d

def PartitionRefined : Prop :=
  ∀ {n : ℕ} {S T : Family n} {L : Rational n}, Partition S → Refinement L S T →
    Partition T ∧ ∀ k, ∃ (i : Fin n) (A : Finset (Domain S i)),
      T k = A.image (label S i) ∧ subpiece (segment L (S i) true) A

end GroupOptimization.GeneralDeltaIP.Shore
