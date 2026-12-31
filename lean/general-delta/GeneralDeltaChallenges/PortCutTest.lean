import GeneralDeltaChallenges.PortCutErase
import GeneralDeltaChallenges.TableDemands

/-! # Bounding the order of a cut from a pinned basis test -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortCut

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut PotentialTable TableRegion Mark Replication

variable {E F V I J W H : Type} {T : Relations.Rel F V} {k m n b : ℕ}
    {P S L R D : Set E} {p : I → E} {f g : Chart I E}
    {own : V → W} {X B : Set W} {Y : Set V} {A C : Set (F ⊕ V)}

def Sample (F : Type) (own : V → W) (X : Set W) (A : Set (F ⊕ V)) :=
  A ⊆ Sum.inr '' (own ⁻¹' X) ∧
    ∀ u v, Sum.inr u ∈ A → Sum.inr v ∈ A → own u = own v → u = v

def Allowed (F : Type) (own : V → W) (X : Set W) (Y : Set V) (A C : Set (F ⊕ V)) :=
  Sample F own X A ∧ C ⊆ Sum.inr '' Y

def RankTest (T : Relations.Rel F V) (own : V → W) (X : Set W) (Y : Set V) (k : ℕ) :=
  ∀ A C H m, Allowed F own X Y A C → A.ncard = m → C.ncard = m →
    Shows T (physical F V) A C m H → m ≤ k

def LowerTest : Prop :=
  ∀ {F V W : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
    (own : V → W) (X : Set W) (Y : Set V) (k : ℕ),
    Spans T (physical F V) →
    (RankTest T own X Y k ↔
      ∀ A C m, Allowed F own X Y A C → Lower T (physical F V) A C m → m ≤ k)

def UnionTest : Prop :=
  ∀ {F V W J : Type} [Fintype F] [Fintype V] [Fintype J] (T : Relations.Rel F V)
    (own : V → W) (X : Set W) (Y : J → Set V) (k : ℕ),
    Spans T (physical F V) → (∀ j, RankTest T own X (Y j) k) →
      RankTest T own X (⋃ j, Y j) (Fintype.card J * k)

def Isolates (T : Relations.Rel F V) (own : V → W) (X : Set W) (Y : Set V)
    (k : ℕ) (B : Set W) (L R : Set (F ⊕ V)) :=
  B ⊆ X ∧ B.ncard ≤ k ∧ Disjoint L R ∧ physical F V ⊆ L ∪ R ∧
  (Sum.inr '' (own ⁻¹' (X \ B))) ⊆ L ∧ (Sum.inr '' Y) ⊆ R ∧
    rk T L + rk T R ≤ finrank (ZMod 2) T + k

def FindCut : Prop :=
  ∀ {F V W : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
    (own : V → W) (X : Set W) (Y : Set V) (k : ℕ),
    Spans T (physical F V) → Disjoint (own ⁻¹' X) Y → RankTest T own X Y k →
      ∃ B L R, Isolates T own X Y k B L R

end GroupOptimization.GeneralDeltaIP.PortCut
