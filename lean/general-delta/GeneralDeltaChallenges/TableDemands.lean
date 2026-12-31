import GeneralDeltaChallenges.TableCut

/-! # Simultaneous assignments to physical sides of minimum order -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Mark Block

variable {E I M J : Type} {U W : Space E} {P S T A B C D L R H Q : Set E} {k m n : ℕ}

def Accept (U : Space E) (P S T : Set E) (m : ℕ) (L R : Set E) :=
  ∃ D, Tight U P (S ∪ L) (T ∪ R) m D

def Uncross : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T : Set E) (m : ℕ),
    Lower U P S T m → ∀ L R L' R' D D',
      Tight U P (S ∪ L) (T ∪ R) m D → Tight U P (S ∪ L') (T ∪ R') m D' →
        Tight U P (S ∪ (L ∪ L')) (T ∪ (R ∩ R')) m (D ∪ D') ∧
        Tight U P (S ∪ (L ∩ L')) (T ∪ (R ∪ R')) m (D ∩ D')

def AllDemands : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E) (m : ℕ),
    Lower U P S T m →
    (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → Accept U P S T m L R) →
      Accept U P S T m A B

def Record (U : Space E) (P : Set E) (allow : Set E → Set E → Prop)
    (S T : Set E) (m : ℕ) :=
  allow S T ∧ S.ncard = m ∧ T.ncard = m ∧ MinimumOrder U P S T m ∧
    ∀ A B, allow A B → ∀ n, Lower U P A B n → n ≤ m

def Best : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P : Set E) (allow : Set E → Set E → Prop),
    Spans U P → allow ∅ ∅ →
    (∀ A B, allow A B → ∀ S ⊆ A, ∀ T ⊆ B, allow S T) →
      ∃ S T m, Record U P allow S T m

def FullAssignment : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (P S T A B : Set E)
    (allow : Set E → Set E → Prop) (m : ℕ),
      Spans U P → Record U P allow S T m →
      (∀ L ⊆ A, L.ncard ≤ 1 → ∀ R ⊆ B, R.ncard ≤ 1 → allow (S ∪ L) (T ∪ R)) →
        Accept U P S T m A B

end GroupOptimization.GeneralDeltaIP.TableCut
