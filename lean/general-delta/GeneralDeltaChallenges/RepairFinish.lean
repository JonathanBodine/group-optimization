import GeneralDeltaChallenges.RepairCopies
import GeneralDeltaChallenges.RepairRecover

/-! # From the two rank reductions to a uniform relation repair -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

def output (E M : Type) : Set (E ⊕ M) := Set.range Sum.inr

def MarkIdentities : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    Clean T ↔ Large T (output E M) 3

def ActiveIdentity : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M),
    (active T).ncard = (live T ∩ output E M).ncard

def EvenExtension : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T W : Relations.Rel E M),
    T ≤ W → EvenMarks T → PairGen W →
    ∃ R, T ≤ R ∧ R ≤ W ∧ EvenMarks R ∧ PairGen R

def EvenFlag : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (A : Set (E ⊕ M)),
    EvenMarks T → (A ∩ output E M).ncard = 2 →
    EvenMarks (T ⊔ Submodule.span (ZMod 2) {flag A})

def MaxClean : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M), ∃ s r, Maximum T s r

def Quiet : Prop :=
  ∀ {I : Type} [Fintype I] (U V : Space I) (O : Set I) (m s : ℕ),
    Section U V → finrank (ZMod 2) V ≤ s →
    (∀ x, Pair.Elementary U x → size O x ≤ m) →
    (live V ∩ O).ncard ≤ m * 2^s

def finishCost (n : ℕ) := 3 * (longBound n * 2^cleanBound n)

def EndRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
    EvenMarks T → (∀ x, Pair.Elementary T x → size (output E M) x ≤ longBound n) →
    (∀ L, Section T L → Clean L → finrank (ZMod 2) L ≤ cleanBound n) →
    ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n

def ReduceOrFinish : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
    EvenMarks T → Limit T (output E M) n →
    (∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ finishCost n) ∨
      ∃ R, EvenMarks R ∧ ∃ s < n, Limit R (output E M) s ∧ distance T R ≤ n-s

def repairCost (n : ℕ) := n + (Finset.range (n+1)).sup finishCost

def EvenRepair : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (n : ℕ),
    EvenMarks T → Limit T (output E M) n →
    ∃ R, EvenMarks R ∧ PairGen R ∧ distance T R ≤ repairCost n

end GroupOptimization.GeneralDeltaIP.PairRepair
