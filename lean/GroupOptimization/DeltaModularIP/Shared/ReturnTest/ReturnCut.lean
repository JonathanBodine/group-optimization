import GroupOptimization.DeltaModularIP.Shared.Cylinder.Fold
import GroupOptimization.DeltaModularIP.Shared.Linkage.Halves

/-! # Replaying the experiment after strip contractions and deletions -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def kept (A B P : Set E) (u : F → E) :=
  Injective u ∧ (Set.range u)ᶜ ⊆ (A ∩ P) ∪ (B \ P)

def actual (T : Relations.Rel E M) (A P : Set E) (u : F → E) :=
  retain u (center T (Sum.inl '' (A ∩ P)))

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

end

/-! # The two tests at a linked separator -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

def smallOrFan [Fintype E] [Fintype M] (U : Relations.Rel E M) (k : ℕ) :=
  Fintype.card M ≤ 1 ∨
    ∃ (I V : Type) (_ : Fintype I) (a b : I → V) (u : M → V),
      translation U ∧ freeInput U ∧ graphTest U a b u k ∧ linkedFan a b u

def onCylinder [Fintype E] (U : Relations.Rel E (Fin (d+1))) (k m : ℕ) :=
  translation U ∧ freeInput U ∧
    ∃ (I V : Type) (_ : Fintype I) (a b : I → V) (u : Fin (d+1) → V),
      graphTest U a b u k ∧ linkedDisk a b u m

def fanCut (T : Relations.Rel E M) (A B P : Set E) (k : ℕ) :=
  ∃ (F G N I : Type) (_ : Fintype F) (_ : Fintype G) (_ : Fintype N) (_ : Fintype I)
    (U : Relations.Rel F N) (a b : G → I) (p : N ⊕ M → I) (u : F ⊕ G → E),
    kept A B P u ∧ actual T A P u = series U (edgeSide a b p Set.univ) ∧ smallOrFan U k

def ringCut (T : Relations.Rel E (Fin (n+1))) (A B P : Set E) (k m : ℕ) :=
  fanCut T A B P k ∨
  ∃ (F G I : Type) (_ : Fintype F) (_ : Fintype G) (_ : Fintype I) (d : ℕ)
    (U : Relations.Rel F (Fin (d+1))) (a b : G → I)
    (p : Fin (d+1) ⊕ Fin (n+1) → I) (u : F ⊕ G → E),
    kept A B P u ∧ actual T A P u = series U (edgeSide a b p Set.univ) ∧
      Annulus a b p ∧ onCylinder U k m

structure Prices (k e m : ℕ) : Prop where
  fan : ∀ {E M : Type} [Fintype E] [Fintype M] (U : Relations.Rel E M),
    smallOrFan U k → repair (dual U) e
  disk : ∀ {E : Type} [Fintype E] {d : ℕ} (U : Relations.Rel E (Fin (d+1))),
    onCylinder U k m → within U e

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

end

/-! # A strip condition stated only in terms of graph tests and separators -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ReturnTest

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open GroupOptimization.DeltaModularIP.Shared.Flag Device Compass WallGraph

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

def Place : Prop :=
  ∀ m s w h : ℕ, 2 ≤ m → 1 ≤ h → ∃ r : ℕ,
    ∀ {E : Type} [Fintype E] (W : Space E), Displayed (@Spokes) W r →
    ∃ (I : Type) (_ : Fintype I) (Z : Space I) (S : Set I), Compression W Z ∧
      h < branchWidth (project Z S) ∧ h < branchWidth (project Z Sᶜ) ∧ Geometric Z S m s w

end GroupOptimization.DeltaModularIP.Shared.ReturnTest

end
