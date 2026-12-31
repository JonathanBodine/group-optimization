import GeneralDeltaChallenges.ReturnCut

/-! # A strip condition stated only in terms of graph tests and separators -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.GeneralDeltaIP.Flag Device Compass WallGraph

def narrow (T : Relations.Rel E M) (D A B P : Set E) (w : ℕ) :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (a b : I → V) (X Y : Set V) (L : Set (Set V)),
    shown T D A B P a b → layers a b X Y L → 2*w+2 ≤ L.ncard → separated a b X Y w

def strips (T : Relations.Rel E M) (C : Set E → Set E → Set E → Prop) (s w : ℕ) :=
  ∀ {J N : Type} [Fintype J] [Fintype N] (q : J → E) (v : M → N) (D : Set E),
    Injective q → Fintype.card J ≤ s → Fintype.card N ≤ s+1 →
    ∃ A B : Set E, Disjoint A B ∧ Disjoint (Set.range q) (A ∪ B) ∧
      ∀ P ⊆ A ∪ B, narrow (restrictTo v T) D A B P w → C A B P

def works [Fintype E] {n : ℕ} (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (T : Relations.Rel E (Fin (n+1))) (k m s w : ℕ) :=
  strips T (fun A B P ↦ fanCut T A B P k) s w ∨
    (DiskOrder a b S p ∧ strips T (fun A B P ↦ ringCut T A B P k m) s w)

def Geometric [Fintype E] (U : Space E) (S : Set E) (m s w : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (n : ℕ) (a b : E → I) (p : Fin (n+1) → I)
    (T : Relations.Rel E (Fin (n+1))), Pair.Supported (domain T) Sᶜ ∧ translation T ∧
      freeInput T ∧ U = PairRepair.matching (edgeSide a b p S) T ∧
      works a b p S T (nonregularity U) m s w

def StripTests : Prop :=
  ∀ s : ℕ, ∃ w : ℕ, ∀ {E I : Type} [Fintype E] {n k m e : ℕ},
    Prices k e m → ∀ (a b : E → I) (p : Fin (n+1) → I) (S : Set E)
    (T : Relations.Rel E (Fin (n+1))), works a b p S T k m s w → experiments a b p S T s e

def Place : Prop :=
  ∀ m s w h : ℕ, 2 ≤ m → 1 ≤ h → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E), Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      h < branchWidth (project Z S) ∧ h < branchWidth (project Z Sᶜ) ∧ Geometric Z S m s w

def Locate : Prop := Place → FindSite

def Main : Prop := Place → Pricing.Remaining → GeneralDelta

end GroupOptimization.GeneralDeltaIP.ReturnTest
