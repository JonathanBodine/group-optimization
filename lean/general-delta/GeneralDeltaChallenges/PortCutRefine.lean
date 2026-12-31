import GeneralDeltaChallenges.PortCutTest

/-! # Refining a partition along an assigned cut -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def Keeps (T T' : Relations.Rel F V) (q : F → H) (t : F → H × Bool) (o : V) :=
  Supports T' t ∧ (∀ e, (t e).1 = q e) ∧
    ∀ j v, v ≠ o → meets T' t j v → meets T q j.1 v

def Separates (T : Relations.Rel F V) (t : F → H × Bool)
    (own : V → W) (X : Set W) (Y : Set V) (o : V) :=
  ∀ j v, v ≠ o → meets T t j v →
    (own v ∈ X → j.2 = true) ∧ (v ∈ Y → j.2 = false)

def Refine : Prop :=
  ∀ {F V W H I : Type} [Fintype F] [Fintype V] [Fintype I]
    (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) (o : V)
    (q : F → H) (p : I → F) (f : Chart I (F ⊕ V)) B L R,
    Identity (Sum.inl ∘ p) f → Supports (LinearMap.range f) q →
    Isolates (LinearMap.range f) own X Y k B L R →
      ∃ (g : Chart I (F ⊕ V)) (t : F → H × Bool),
        Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧ loss f g ≤ k + 1 ∧
        Keeps (LinearMap.range f) (LinearMap.range g) q t o ∧
        Separates (LinearMap.range g) t own (X \ B) Y o

def Remove : Prop :=
  ∀ {F V W H : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
    (q : F → H) (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) (o : V),
      Faithful T → Supports T q → Disjoint (own ⁻¹' X) Y → RankTest T own X Y k →
      ∃ (T' : Relations.Rel F V) (t : F → H × Bool) (B : Set W),
        Faithful T' ∧ EvenMarks T' ∧ distance T T' ≤ k + 1 ∧ B ⊆ X ∧ B.ncard ≤ k ∧
        Keeps T T' q t o ∧ Separates T' t own (X \ B) Y o

end GroupOptimization.GeneralDeltaIP.PortCut
