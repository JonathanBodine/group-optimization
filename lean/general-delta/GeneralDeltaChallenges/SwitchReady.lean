import GeneralDeltaChallenges.SwitchSeparated
import GeneralDeltaChallenges.TableParts

/-! # Using a geometric dichotomy to bound separated bases and localize the display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Switch

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication

variable {E I J V W R C : Type} {p q r m n k s L : ℕ}
    {a z : E → V} {A : I → Bits V} {x : R → V} {t : V → Option J}

open BoxGrid Subdivision

variable {F G B : Type} {x : J → V} {S T X Y : Set V}

open PotentialTable TableEdit TableCut TableRegion

def Apart (own : V → W) (near : W → W → Prop) (S : Set V) :=
  ∀ u ∈ S, ∀ v ∈ S, near (own u) (own v) → u = v

def Ready (a z : E → V) (own : V → W) (ok deep : Set W) (near : W → W → Prop)
    (h n s k : ℕ) :=
  ∀ X Y : Set V, X ⊆ own ⁻¹' (ok ∩ neighborhood near deep) → Y ⊆ own ⁻¹' ok →
    Disjoint X Y → Apart own near (X ∪ Y) → X.ncard = Y.ncard → k < Y.ncard →
      Flexible a z X Y h n s

def BasisTest : Prop :=
  ∀ m h n s, Obstruction m h n s →
    ∀ {F V W E : Type} [Fintype F] [Fintype V] [Fintype E] (a z : E → V)
      (T : Relations.Rel F V) (own : V → W) (ok deep : Set W) (near : W → W → Prop) (k : ℕ),
      Faithful T → EvenMarks T → ¬ HasMinor (display a z T) (Clique.gradient m) →
      Ready a z own ok deep near h n s k → Test T own ok deep near k

def Localize : Prop :=
  ∀ m, ∃ h n s, ∀ {F V W C E : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C] [Fintype E]
    (U : Relations.Rel F E) (a z : E → V)
    (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
    U.map (marks F E) = tension (ZMod 2) a z → ¬ HasMinor U (Clique.gradient m) →
    Coloring near col → own o ∉ ok → Ready a z own ok deep near h n s k →
      ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F V) (t : F → H) (B : Set W),
        Faithful T ∧ EvenMarks T ∧ B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
        distance U (display a z T) ≤ localCost k (Fintype.card (C × C)) ∧
        Localized T t own ok deep near B

end GroupOptimization.GeneralDeltaIP.Switch
