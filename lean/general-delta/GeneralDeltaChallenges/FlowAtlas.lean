import GeneralDeltaChallenges.FlowRepair
import GeneralDeltaChallenges.FlowOrder
import GeneralDeltaChallenges.Numbering

/-! # Ordered short returns on the signed lift of a menu instance -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

structure Atlas (n : ℕ) (G : Type) where
  y : State (Fin n) → ℚ
  count : ℕ
  state : Fin count → Finset (State (Fin n))
  close : State (Fin n) → Finset (State (Fin n))
  tag : State (Fin n) → State (Fin n) → G

namespace Atlas

def number (n : ℕ) : Stable.Numbering (State (Fin n)) :=
  (Stable.Numbering.fin n).prod .binary

variable {n g : ℕ} {G : Type} (A : Atlas n G)

def input (e : Fin g ≃ G) : Value :=
  let N := number n
  .pair (N.table fun v ↦ .rat (A.y v))
    (.pair (.vec A.count fun i ↦ N.bits (A.state i))
      (.pair (N.table fun i ↦ N.bits (A.close i))
        (N.table fun i ↦ N.table fun j ↦ .groupIndex e (A.tag i j))))

def Edge (X Y : Finset (State (Fin n))) :=
  X ∈ Set.range A.state ∧ Y ∈ Set.range A.state ∧ Y ⊂ X ∧ ∃ u, X \ Y ⊆ A.close u

variable {I : Type} (D : GainMultidigraph (State (Fin n)) I G) (w : I → ℚ)

def crosses (X : Finset (State (Fin n))) (j : I) := ¬ (D.tail j ∈ X ↔ D.head j ∈ X)

def hits (W : List (Walk D)) (X : Finset (State (Fin n))) :=
  ((W.flatMap Walk.arcs).filter fun j ↦ decide (crosses D X j)).length

def Covers (M B : ℕ) :=
  ∅ ∈ Set.range A.state ∧ univ ∈ Set.range A.state ∧
  ∀ W : List (Walk D), W.length ≤ M → ((W.flatMap Walk.arcs).map w).sum ≤ M →
    Relation.ReflTransGen (fun X Y ↦ A.Edge X Y ∧ hits D W X ≤ B) univ ∅

variable [AddCommGroup G]

def Routed (H : AddSubgroup G) :=
  ∀ u v, v ∈ A.close u → ∃ (p q : Walk D),
    p.start = u ∧ p.finish = v ∧ q.start = v ∧ q.finish = u ∧
    (p.arcs.map w).sum ≤ 1/16 ∧ (q.arcs.map w).sum ≤ 1/16 ∧ p.gain - A.tag u v ∈ H

variable {J : Instance G} {E : Type} (R : J.Roots E) (A : Atlas J.n G)

def len (b : ℚ) (j : E × Bool) : ℚ :=
  (R.w j.1 : ℚ) / b + A.y (R.graph.head j) + A.y (mate (R.graph.tail j))

structure Good (H : AddSubgroup G) (b : ℚ) (P M B : ℕ) : Prop where
  nonneg : ∀ v, 0 ≤ A.y v
  budget : ∑ v, A.y v ≤ P
  charge : ∀ W : Walk R.graph, W.finish = W.start → W.gain ∉ H →
    1 ≤ (W.arcs.map (A.len R b)).sum
  covers : A.Covers R.graph (fun j ↦ 4 * A.len R b j) M B
  routed : A.Routed R.graph (A.len R b) H

def Robust (H : AddSubgroup G) (K c : ℕ) (τ : ℚ) :=
  ∃ S : Finset (E × Bool), K * ∑ j ∈ S, (R.w j.1 : ℚ) ≤ τ ∧
    ∀ X : Finset (State (Fin J.n)), X.card ≤ c →
      ∃ C : SimpleCycle R.graph, C.gain ∉ H ∧ Disjoint C.verts X ∧
        ∀ j ∈ C.arcs, j ∈ S

end Atlas

def AtlasPrice : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G) (c K : ℕ), 0 < K →
    ∃ P C : ℕ, 0 < C ∧ ∀ M : ℕ, ∃ B : ℕ, ∀ r U : ℕ, 0 < U →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {t : Ω → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ .rat (t i)) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < t i) →
    ∃ (m : Ω → ℕ) (R : ∀ i, (J i).Roots (Fin (m i))), (∀ i, (R i).Full) ∧
      ∀ H : AddSubgroup G, ∃ (yes : Ω → Prop) (A : ∀ i, Atlas (J i).n G),
        BitData src (fun i ↦ .pair (.bit (decide (yes i))) ((A i).input e)) ∧
        ∀ i, (¬yes i → Atlas.Robust (R i) H K c ((t i : ℚ) / U)) ∧
          (yes i → (A i).Good (R i) H ((t i : ℚ) / U / C) P M B)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
