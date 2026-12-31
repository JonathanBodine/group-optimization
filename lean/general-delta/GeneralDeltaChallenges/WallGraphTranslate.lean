import GeneralDeltaChallenges.WallGraphCore
import GeneralDeltaChallenges.WallRegionPlace

/-! # Physical subwalls with no exit along the larger wall -/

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

def Stays (W : Drawing a b X h) (R : Drawing a b X g) :=
  ∀ e ∈ Set.range W.steps, hit a b (core R) e →
    a e ∈ Set.range R.nodes ∧ b e ∈ Set.range R.nodes

structure Aligned (W : Drawing a b X h) (R : Drawing a b X g) (i j : ℕ) : Prop where
  sub : Set.range R.nodes ⊆ Set.range W.nodes
  edges : Set.range R.steps ⊆ Set.range W.steps
  sites : ∀ u : Site g, ∃ v : Site h, col v = i + col u ∧ row v = j + row u ∧
    R.nodes (.inl u) = W.nodes (.inl v)
  links : ∀ e : Link g, ∃ f : Link h, col (lo h f) = i + col (lo g e) ∧
    row (lo h f) = j + row (lo g e) ∧ col (hi h f) = i + col (hi g e) ∧
    row (hi h f) = j + row (hi g e) ∧
    (∀ k, ∃ t, R.nodes (.inr ⟨e,k⟩) = W.nodes (.inr ⟨f,t⟩))
  copy : ∃ p l, WallRegion.Placed i j (s := g) (r := h) p l ∧
    Set.range R.nodes = Set.range (W.nodes ∘ WallRegion.node W.d p l) ∧
    Set.range R.steps = Set.range (W.steps ∘ WallRegion.step W.d l) ∧
    outline R = (W.nodes ∘ WallRegion.node W.d p l) '' rim (W.d ∘ l) ∧
    ∀ u, R.nodes (.inl u) = W.nodes (.inl (p u))
  stays : Stays W R

def Translate : Prop :=
  ∀ {M V : Type} (a b : M → V) (X : Set M) (h : ℕ) (W : Drawing a b X h)
    (g i j : ℕ), 5 ≤ g → g%2 = 1 → 1 ≤ i → 1 ≤ j → i+2*g < 2*h → j+g < h →
      (i+j)%2 = 0 → ∃ R : Drawing a b X g, Aligned W R i j

end GroupOptimization.GeneralDeltaIP.WallGraph
