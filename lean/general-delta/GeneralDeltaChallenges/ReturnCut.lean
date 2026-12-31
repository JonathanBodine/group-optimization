import GeneralDeltaChallenges.ReturnTest
import GeneralDeltaChallenges.TransportSphere

/-! # The two tests at a linked separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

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

def Uniform : Prop := ∀ k, ∃ e m, 2 ≤ m ∧ Prices k e m

def ReturnFan : Prop :=
  ∀ {E M N J : Type} [Fintype E] [Fintype M] [Fintype N] [Fintype J] {k e m : ℕ},
    Prices k e m → ∀ (T : Relations.Rel E M) (v : M → N)
    (D A B P : Set E) (q : J → E), Injective q → Disjoint (Set.range q) (A ∪ B) →
    fanCut T A B P k → repair (dual (observe (restrictTo v T) (finalPins D A B P)ᶜ q)) e

def ReturnDisk : Prop :=
  ∀ {E J : Type} [Fintype E] [Fintype J] {k e m n l : ℕ}, Prices k e m →
    ∀ (T : Relations.Rel E (Fin (n+1))) (i : Fin (l+1) ↪o Fin (n+1))
    (v : Fin (n+1) → Fin (l+1)) (D A B P : Set E) (q : J → E),
    groups i v → Injective q → Disjoint (Set.range q) (A ∪ B) →
    ringCut T A B P k m → within (observe (restrictTo v T) (finalPins D A B P)ᶜ q) e

end GroupOptimization.GeneralDeltaIP.ReturnTest
