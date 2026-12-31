import GeneralDeltaChallenges.TableTest

/-! # Localization of the physical summands of a potential display -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

variable {H : Type} {t : F → H}

def Supports (T : Relations.Rel F V) (t : F → H) :=
  ∀ h, ∀ z ∈ T, ∃ y ∈ T, phys F V y = (t ⁻¹' {h}).indicator (phys F V z)

def meets (T : Relations.Rel F V) (t : F → H) (h : H) (v : V) :=
  ∃ z ∈ T, (∀ e, t e ≠ h → z (.inl e) = 0) ∧ z (.inr v) ≠ 0

def Localized (T : Relations.Rel F V) (t : F → H) (own : V → W)
    (ok deep : Set W) (near : W → W → Prop) (B : Set W) :=
  Supports T t ∧ ∀ h u v,
    own u ∈ ok ∩ deep → own u ∉ B → own v ∈ ok → own v ∉ B →
    meets T t h u → meets T t h v → near (own u) (own v)

def ToParts : Prop :=
  ∀ {F V W I H : Type} [Fintype I] (own : V → W) (ok deep : Set W)
    (near : W → W → Prop) (B : Set W) (p : I → F) (f : Chart I (F ⊕ V)) (t : F → H),
    Identity (Sum.inl ∘ p) f → Local own ok deep near B p f t →
      Localized (LinearMap.range f) t own ok deep near B

def DisplayEdit : Prop :=
  ∀ {F V W C I : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C] [Fintype I]
    (U : Relations.Rel F I) (a z : I → V)
    (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
    U.map (marks F I) = Subdivision.tension (ZMod 2) a z →
    Coloring near col → own o ∉ ok → Test (canonical a z U) own ok deep near k →
      ∃ (H : Type) (_ : Fintype H) (T : Relations.Rel F V) (t : F → H) (B : Set W),
        Faithful T ∧ EvenMarks T ∧ B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
        distance U (display a z T) ≤ localCost k (Fintype.card (C × C)) ∧
        Localized T t own ok deep near B

end GroupOptimization.GeneralDeltaIP.TableRegion
