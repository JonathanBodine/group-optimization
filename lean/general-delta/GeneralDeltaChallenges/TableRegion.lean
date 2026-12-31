import GeneralDeltaChallenges.TableBasis

/-! # Separating distant mark groups by pairs of colors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.TableRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations TableEdit TableCut TableCluster PotentialTable

variable {F V W I C : Type} {T : Relations.Rel F V} {k m n : ℕ}
    {own : V → W} {ok deep : Set W} {near : W → W → Prop}
    {col : W → C} {j : C × C} {x y z : W} {u v : V} {B : Set W}

/-- No two sites of one color have a common neighbor, including themselves. -/
structure Coloring (near : W → W → Prop) (col : W → C) : Prop where
  self : ∀ x, near x x
  swap : ∀ {x y}, near x y → near y x
  unique : ∀ {x y z}, near x y → near x z → col y = col z → y = z

def used (ok : Set W) (col : W → C) (j : C × C) :=
  {x ∈ ok | col x = j.1 ∨ col x = j.2}

def rep (ok : Set W) (near : W → W → Prop) (col : W → C) (j : C × C) (x : W) :=
  if h : ∃ y ∈ ok, col y = j.1 ∧ near x y then h.choose else x

def cluster (F : Type) (own : V → W) (ok : Set W) (near : W → W → Prop)
    (col : W → C) (j : C × C) (y : W) : Set (F ⊕ V) :=
  Sum.inr '' {v | own v ∈ used ok col j ∧ rep ok near col j (own v) = y}

def flexible (ok deep : Set W) (near : W → W → Prop) (col : W → C) (j : C × C) :=
  rep ok near col j '' (used ok col j ∩ deep)

def neighborhood (near : W → W → Prop) (deep : Set W) :=
  {y | ∃ x ∈ deep, near x y}

def SameCluster : Prop :=
  ∀ {W C : Type} (ok : Set W) (near : W → W → Prop) (col : W → C),
    Coloring near col → ∀ (j : C × C) (x y : W), x ∈ used ok col j → y ∈ used ok col j →
      (rep ok near col j x = rep ok near col j y ↔ near x y)

def ClusterLayout : Prop :=
  ∀ {F V W C : Type} (own : V → W) (ok : Set W)
    (near : W → W → Prop) (col : W → C) (j : C × C),
    Layout (physical F V) (cluster F own ok near col j)

def skipped (ok : Set W) (near : W → W → Prop) (col : W → C) (D : C × C → Set W) :=
  ⋃ j, used ok col j ∩ (rep ok near col j ⁻¹' D j)

def FewSkipped : Prop :=
  ∀ {W C : Type} [Fintype W] [Fintype C] (ok : Set W) (near : W → W → Prop)
    (col : W → C) (D : C × C → Set W) (k : ℕ), Coloring near col →
    (∀ j, (D j).ncard ≤ 2*k) → (skipped ok near col D).ncard ≤ Fintype.card (C × C) * (4*k)

end GroupOptimization.GeneralDeltaIP.TableRegion
