import GeneralDeltaChallenges.RepairDisk
import GeneralDeltaChallenges.WallGraphFirst

/-! # The second compression reduced to interface rank -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

open WallGraph Compass Device GroupOptimization.GeneralDeltaIP.Flag

def testRank [Fintype E] {n : ℕ} (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (R : Relations.Rel E (Fin (n+1))) (t : ℕ) :=
  Limit (coeff R Sᶜ) (output E (Fin (n+1))) t ∨
  (DiskOrder a b S p ∧ Limit (gaps R (cyclic n)) (output E (Fin (n+1))) t)

def Interface [Fintype E] (U : Space E) (S : Set E) (t : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (n : ℕ) (a b : E → I) (p : Fin (n+1) → I)
    (R : Relations.Rel E (Fin (n+1))), Pair.Supported (domain R) Sᶜ ∧ translation R ∧
      U = matching (edgeSide a b p S) R ∧ testRank a b p S R t

def RankJoin : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E) (t w : ℕ),
    Interface U S t → w < branchWidth (project U S) → w < branchWidth (project U Sᶜ) →
    WidthJoin U (repairCost t) w

def Locate : Prop :=
  ∀ k : ℕ, ∃ t : ℕ, ∀ w : ℕ, 1 ≤ w → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E),
    nonregularity W ≤ k → Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      w < branchWidth (project Z S) ∧ w < branchWidth (project Z Sᶜ) ∧ Interface Z S t

def ToSecond : Prop := Locate → SecondCompression

def ToMain : Prop := Locate → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.PairRepair
