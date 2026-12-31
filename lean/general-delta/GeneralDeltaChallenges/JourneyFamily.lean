import GeneralDeltaChallenges.JourneyTimed

/-! # A family of disjoint walks with prescribed starting vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open DirectedPaths WallGraph Traversal

variable {E V F I J K M X : Type} {d h m n t k l r b : ℕ}

structure Road (a b : E → V) where
  n : ℕ
  pos : Fin (n+1) → V
  walk : Walk a b Set.univ pos

def Road.used {a b : E → V} (P : Road a b) := Set.range P.pos

structure Family (a b : E → V) (p : I → V) (Y : Set V) where
  line : I → Road a b
  start : ∀ i, (line i).pos 0 = p i
  finish : ∀ i, (line i).pos (Fin.last (line i).n) ∈ Y
  dis : Pairwise (fun i j ↦ Disjoint (line i).used (line j).used)

def Paths (a b : E → V) (p : I → V) (Y : Set V) :=
  ∃ T : I → Set V, Pairwise (fun i j ↦ Disjoint (T i) (T j)) ∧
    ∀ i, whole a b (T i) ∧ p i ∈ T i ∧ meets Y (T i)

def graph (a b : E → V) : Digraph V := ⟨Adj a b Set.univ⟩

def ToLinkage : Prop :=
  ∀ {E V : Type} [Fintype V] {d : ℕ} (a b : E → V) (p : Fin d → V) (Y : Set V),
    Paths a b p Y → ∃ L : Linkage (graph a b) d,
      (L.starts : Set V) = Set.range p ∧ (L.ends : Set V) ⊆ Y

structure Heights {a b : E → V} {p : I → V} {Y : Set V} (Q : Family a b p Y)
    (H : V → V → Prop) (u v : V → ℤ) : Prop where
  node : ∀ x, u x ≤ v x
  jumps : ∀ x, u x < v x → ∃ i, x ∈ (Q.line i).used
  free : ∀ x y, x ∉ Y → y ∉ Set.range p → Adj a b Set.univ x y → H x y → u y ≤ v x
  step : ∀ i, ∀ j : Fin (Q.line i).n,
    let x := (Q.line i).pos j.castSucc
    let y := (Q.line i).pos j.succ
    v x ≤ u y ∧ (¬ H x y → v x < u y)

def OfLinkage : Prop :=
  ∀ {E V : Type} {d : ℕ} (a b : E → V) (p : Fin d → V) (Y : Set V)
    (L : Linkage (graph a b) d) (H : V → V → Prop) (u v : V → ℤ),
    (L.starts : Set V) = Set.range p → (L.ends : Set V) ⊆ Y →
    Timed L L.starts L.ends H u v →
    ∃ Q : Family a b p Y, Heights Q H u v

def Choose : Prop :=
  ∀ {E V : Type} [Fintype V] {d : ℕ} (a b : E → V) (p : Fin d → V)
    (Y : Set V) (H : V → V → Prop), Paths a b p Y →
    ∃ (Q : Family a b p Y) (u v : V → ℤ), Heights Q H u v

end GroupOptimization.GeneralDeltaIP.Journey
