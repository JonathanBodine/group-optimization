import GeneralDeltaChallenges.TableRegion

/-! # A basis test for separated mark positions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

def lists (F : Type) (own : V → W) (ok deep : Set W) (near : W → W → Prop)
    (S T : Set (F ⊕ V)) :=
  S ⊆ Sum.inr '' (own ⁻¹' (ok ∩ neighborhood near deep)) ∧
  T ⊆ Sum.inr '' (own ⁻¹' ok) ∧ Disjoint S T ∧
  ∀ u v, Sum.inr u ∈ S ∪ T → Sum.inr v ∈ S ∪ T → near (own u) (own v) → u = v

/-- Bound the size of a common square basis on the two separated lists.
The remaining equations are exposed using physical pins only. -/
def Test (T : Relations.Rel F V) (own : V → W) (ok deep : Set W)
    (near : W → W → Prop) (k : ℕ) :=
  ∀ A B H m, lists F own ok deep near A B → A.ncard = m → B.ncard = m →
    Shows T (physical F V) A B m H → m ≤ k

def TestBound : Prop :=
  ∀ {F V W C : Type} [Fintype F] [Fintype V] (T : Relations.Rel F V)
    (own : V → W) (ok deep : Set W) (near : W → W → Prop) (col : W → C) (k : ℕ),
      Coloring near col → Test T own ok deep near k → ∀ j,
        Bounded T (physical F V) (cluster F own ok near col j) (flexible ok deep near col j) k

def Local (own : V → W) (ok deep : Set W) (near : W → W → Prop) (B : Set W)
    (p : I → F) (f : Chart I (F ⊕ V)) {H : Type} (t : F → H) :=
  (∀ i e, entry f i (.inl e) ≠ 0 → t (p i) = t e) ∧
  ∀ i l u v, t (p i) = t (p l) →
    own u ∈ ok ∩ deep → own u ∉ B → own v ∈ ok → own v ∉ B →
    entry f i (.inr u) ≠ 0 → entry f l (.inr v) ≠ 0 → near (own u) (own v)

def localCost (k n : ℕ) := mergeBudget (4*k) n + 1

def LocalEdit : Prop :=
  ∀ {F V W C : Type} [Fintype F] [Fintype V] [Fintype W] [Fintype C]
    (T : Relations.Rel F V) (own : V → W) (ok deep : Set W)
    (near : W → W → Prop) (col : W → C) (k : ℕ) (o : V),
    Faithful T → Coloring near col → own o ∉ ok → Test T own ok deep near k →
      ∃ (I H : Type) (_ : Fintype I) (_ : Fintype H)
        (p : I → F) (g : Chart I (F ⊕ V)) (t : F → H) (B : Set W),
        Identity (Sum.inl ∘ p) g ∧ EvenMarks (LinearMap.range g) ∧
        B.ncard ≤ Fintype.card (C × C) * (4*k) ∧
        distance T (LinearMap.range g) ≤ localCost k (Fintype.card (C × C)) ∧
        Local own ok deep near B p g t

end GroupOptimization.GeneralDeltaIP.TableRegion
