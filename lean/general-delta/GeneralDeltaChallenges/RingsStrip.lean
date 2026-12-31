import GeneralDeltaChallenges.RingsBarrier
import GeneralDeltaChallenges.TerraceMove

/-! # Contracting and deleting labels before the protected rings -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Rings

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal Linkage Scenery Strip
open Terrace (sub induced)

variable {E V F I J K M X Y Z : Type} {d h m n t k l i j w r s : ℕ}

def slice (f : V → ℕ) (U : Set V) (i : ℕ) := ring f i ∩ U

def row (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  Terrace.touches G S (fun x ↦ f x / 2) i j ∩ Terrace.across G (G.graph \ S) f

def gap (G : Scene E V) (S : Set E) (f : V → ℕ) (i j : ℕ) :=
  Terrace.touches G S (fun x ↦ f x / 2) i j \ Terrace.across G (G.graph \ S) f

def zone (f : V → ℕ) (U : Set V) (i j : ℕ) :=
  {x | x ∈ U ∧ 2*i ≤ f x ∧ f x ≤ 2*j}

structure First (G : Scene E V) (H : Set E) (f : V → ℕ) (n : ℕ)
    (c : V → V) (Z : Set E) : Prop where
  move : Terrace.Move G H f (2*n) c Z
  start : ∀ x, f x = 0 → c x = x
  pin : ∃ P ⊆ H, P ⊆ Z ∧ Collapse G P c

def OpenStrip : Prop :=
  ∀ {E V I : Type} (G : Scene E V) (S : Set E) (p : I → V) (f : V → ℕ) (i j n : ℕ),
    (∀ x ∈ G.rim, f x = 0) → (∀ x, 2*n ≤ f (p x)) → 0 < i → j < n →
    let A := row G S f i j
    let B := gap G S f i j
    Window G S p A B ∧ Disjoint A B ∧
    A ∪ B = Terrace.touches G S (fun x ↦ f x / 2) i j ∧
    ∀ (P : Set E) (c : V → V), Collapse G (A ∩ P) c →
      First G (G.graph \ S) f n c (discarded A B P) ∧
      let X := zone f (Set.range c) i j
      let L := induced (c ∘ G.a) (c ∘ G.b) (active G S A B P) X
      Strict (reroute G c) S p A B P (Subtype.val : L → E) X

def KeepRow : Prop :=
  ∀ {E V : Type} {G : Scene E V} {H Z : Set E} {f : V → ℕ} {n : ℕ} {c : V → V},
    First G H f n c Z → ∀ i, Tied G.a G.b H (ring f i) →
    Tied (c ∘ G.a) (c ∘ G.b) (H \ Z) (slice f (Set.range c) i)

def Stay : Prop :=
  ∀ {E V : Type} [Fintype E] {d m n l : ℕ} {G : Scene E V} {H Z : Set E}
    {f : V → ℕ} {c : V → V} {u : Fin (d+1) → V} {p : Fin (m+1) → V},
    Deep G.a G.b H f u p n l → n ≤ l → First G H f n c Z →
    Deep (c ∘ G.a) (c ∘ G.b) (H \ Z) f u p n l

end GroupOptimization.GeneralDeltaIP.Rings
