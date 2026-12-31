import GeneralDeltaChallenges.WallGraphBlock
import GeneralDeltaChallenges.WallGraphThin
import GeneralDeltaChallenges.WallGraphSpans

/-! # Excluding a simultaneous escape to a connected exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

def Blocks (W : Drawing a b X h) {I : Type} (B : I → Set V) (d : ℕ) :=
  (∀ i, B i ⊆ Set.range W.nodes) ∧
    (∀ i x, W.nodes x ∈ B i → inside (owner W.d x) d) ∧
    ∀ i j x y, W.nodes x ∈ B i → W.nodes y ∈ B j →
      far d (owner W.d x) (owner W.d y) → i = j

def EscapeSpans : Prop :=
  ∀ {M V I : Type} [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
    (d n r : ℕ), Blocks W B r → (∀ i, Disjoint (B i) (A ∪ T)) →
    Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
    degree a b Y d → Tied a b Y T → quota d n ≤ Fintype.card I →
    FromBlocks a b B A T →
      ∃ (x : Fin n × Bool → Tracks.Mark W.d) (S : Fin n → Set V), Spans W x S r

def Arrest : Prop :=
  ∀ {M V I : Type} [Fintype M] [Fintype V] [Fintype I] (a b : M → V) (X : Set M)
    (h : ℕ) (W : Drawing a b X h) (B : I → Set V) (A T : Set V) (Y : Set M)
    (d p : ℕ), DeviceClique.Lacks p (graph a b) → 2*spacing p ≤ h →
    Blocks W B (spacing p) → Disjoint (Set.range W.nodes) (A ∪ T) → Disjoint A T →
    degree a b Y d → Tied a b Y T → quota d (p*p) ≤ Fintype.card I →
    ∃ (i : I) (D K : Set V), D ⊆ A ∪ T ∧ D.ncard < Fintype.card I ∧ Blocked a b (B i) A T D K

end GroupOptimization.GeneralDeltaIP.WallGraph
