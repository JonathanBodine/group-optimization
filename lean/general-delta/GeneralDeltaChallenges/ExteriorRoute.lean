import GeneralDeltaChallenges.ExteriorLevels
import GeneralDeltaChallenges.ExteriorDisk

/-! # The second compression from bounded experiments at the wide cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Transport Interpolation

variable {E F M N I J L K : Type} {A B C D X Y Z : Set I} {S : Set E}
    {U V W : Space I} {T : Relations.Rel E M} {x y z : Bits I}
    {m n k r t : ℕ}

open WallGraph Compass Device GroupOptimization.GeneralDeltaIP.Flag

def experiments [Fintype E] {n : ℕ} (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (T : Relations.Rel E (Fin (n+1))) (s e : ℕ) :=
  (∃ o, levelTests T o s s e) ∨ (DiskOrder a b S p ∧ diskTests T s s e)

def site [Fintype E] (U : Space E) (S : Set E) (s e : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (n : ℕ) (a b : E → I) (p : Fin (n+1) → I)
    (T : Relations.Rel E (Fin (n+1))), Pair.Supported (domain T) Sᶜ ∧ translation T ∧
      freeInput T ∧ U = PairRepair.matching (edgeSide a b p S) T ∧ experiments a b p S T s e

def TrialsRank : Prop :=
  ∀ e : ℕ, ∃ s t : ℕ, ∀ {E I : Type} [Fintype E] {n : ℕ} (a b : E → I)
    (p : Fin (n+1) → I) (S : Set E) (T : Relations.Rel E (Fin (n+1))),
    translation T → freeInput T → experiments a b p S T s e → testRank a b p S T t

def SiteRank : Prop :=
  ∀ e : ℕ, ∃ s t : ℕ, ∀ {E : Type} [Fintype E] (U : Space E) (S : Set E),
    site U S s e → Interface U S t

def FindSite : Prop :=
  ∀ k : ℕ, ∃ e : ℕ, ∀ s w : ℕ, 1 ≤ w → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E),
    nonregularity W ≤ k → Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      w < branchWidth (project Z S) ∧ w < branchWidth (project Z Sᶜ) ∧ site Z S s e

def LocateByTests : Prop := FindSite → Locate

def ToSecond : Prop := FindSite → SecondCompression

def ToMain : Prop := FindSite → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.Exterior
