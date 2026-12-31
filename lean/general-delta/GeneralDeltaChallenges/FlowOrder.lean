import GeneralDeltaChallenges.FlowToll

/-! # Orders with bounded crossings for hidden lists of short walks -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Orders

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Plan (n : ℕ) (G : Type) where
  count : ℕ
  state : Fin count → Finset (Fin n)
  close : Fin n → Finset (Fin n)
  tag : Fin n → Fin n → G

variable {n e : ℕ} {G : Type} (P : Plan n G)

def Plan.input {m : ℕ} (g : Fin m ≃ G) : Value :=
  .pair (.vec P.count fun i ↦ .mask (P.state i)) (.pair (.vec n fun i ↦ .mask (P.close i))
    (.vec n fun i ↦ .labels g (P.tag i)))

/-- An edge emits the difference. Strict inclusion gives acyclicity. -/
def Plan.Edge (A B : Finset (Fin n)) :=
  A ∈ Set.range P.state ∧ B ∈ Set.range P.state ∧ B ⊂ A ∧ ∃ u, A \ B ⊆ P.close u

variable (D : GainMultidigraph (Fin n) (Fin e) G) (w : Fin e → ℚ)

def crosses (A : Finset (Fin n)) (j : Fin e) := ¬ (D.tail j ∈ A ↔ D.head j ∈ A)

def hits (W : List (Walk D)) (A : Finset (Fin n)) :=
  ((W.flatMap Walk.arcs).filter fun j ↦ decide (crosses D A j)).length

def Plan.Covers (M B : ℕ) :=
  ∅ ∈ Set.range P.state ∧ univ ∈ Set.range P.state ∧
  ∀ W : List (Walk D), W.length ≤ M → ((W.flatMap Walk.arcs).map w).sum ≤ M →
    Relation.ReflTransGen (fun X Y ↦ P.Edge X Y ∧ hits D W X ≤ B) univ ∅

variable [AddCommGroup G]

def Plan.Routed :=
  ∀ u v, v ∈ P.close u → ∃ (p q : Walk D),
    p.start = u ∧ p.finish = v ∧ q.start = v ∧ q.finish = u ∧
    (p.arcs.map w).sum ≤ 1/4 ∧ (q.arcs.map w).sum ≤ 1/4 ∧ p.gain = P.tag u v

def FlowOrder : Prop :=
  ∀ M : ℕ, ∃ B : ℕ, ∀ {Ω : Type} {src : Ω → Value} {n e : Ω → ℕ}
    {tail head : ∀ i, Fin (e i) → Fin (n i)} {L : ∀ i, Labelling.{0} (e i)}
    {w : ∀ i, Fin (e i) → ℚ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ .idx (n i)) →
    BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (tail i j).val) →
    BitData src (fun i ↦ .vec (e i) fun j ↦ .idx (head i j).val) →
    BitData src (fun i ↦ (L i).input) → BitData src (fun i ↦ .rats (w i)) →
    (∀ i, 0 ≤ w i) →
    ∃ P : ∀ i, Plan (n i) (L i).G,
      BitData src (fun i ↦ (P i).input (L i).e) ∧
      ∀ i, let D := Tolls.network (tail i) (head i) (L i)
           (P i).Covers D (w i) M B ∧ (P i).Routed D (w i)

end GroupOptimization.GeneralDeltaIP.Flow.Orders
