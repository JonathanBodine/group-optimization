import GeneralDeltaChallenges.Paper3WallSigns
import GeneralDeltaChallenges.RegularFromCap

/-!
# A bounded search tree for Theorem 3.16(3)

The program keeps an explicit model, never calling a grid-minor finder.
The choices specify tie breaking for its graph and linear-algebra
subroutines. No cap evaluation is used. Both children of a split are
computed, and the first verified answer wins. All choices satisfying
the local specifications are safe.

The cost model counts calls to graph and matrix primitives on explicit
tables. It charges a full allowance for the internal cut-improvement
loop, including two directed Menger calls per trial. A successful
terminal orientation is checked by equality of rational row spaces.
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

open Binary Relations Function Saturation Cap Replication WallGraph Subdivision Wall
open Module (finrank)
open scoped Classical

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


/-- The side length in cells at a node with k levels left. -/
def stage (t k : ℕ) := 18^k * (4*t)

abbrev Square (a b : E → V) (n : ℕ) :=
  {R : Grid.Vertex n → Set V // Model a b Set.univ Interior.left Interior.right R}

structure Crop (a b : E → V) (m : ℕ) where
  labels : Set E
  grid : Square (a ∘ (Subtype.val : labels → E)) (b ∘ Subtype.val) m

structure Pair (a b : E → V) (m : ℕ) where
  left : Crop a b m
  right : Crop a b m
  disjoint : Disjoint left.labels right.labels
  free : ∀ z ∈ WallGraph.graph a b, ∃ y ∈ WallGraph.graph a b,
    Set.EqOn y 0 left.labels ∧ Set.EqOn y z right.labels

/-- Polynomial primitives. The local specifications have explicit
implementations by basis scans, disjoint subrectangles, directed cut
improvement and joining at most three incident ends in each branch. -/
structure Choices where
  outside : ∀ {E : Type} [Fintype E] (U W : Space E), ¬ U ≤ W → {z // z ∈ U ∧ z ∉ W}
  balance : ∀ {E V : Type} [Fintype E] {a b : E → V} {m : ℕ},
    0 < m → Square a b (18*m) → (z : Bits E) →
    {C : Crop a b m // ∃ y ∈ WallGraph.graph a b, Set.EqOn y z C.labels}
  split : ∀ {E V : Type} {a b : E → V} {m : ℕ},
    0 < m → Square a b (18*m) → Pair a b m
  route : ∀ {E V : Type} {a b : E → V} {t : ℕ},
    Square a b (stage t 0) → Mapping a b Set.univ (lo t) (hi t)

structure Answer (a b : E → V) (L : Submodule ℚ (E → ℚ)) (t : ℕ) where
  M : Mapping a b Set.univ (lo t) (hi t)
  sign : Steps M.d → Bool
  valid : copies L M.steps = RationalWall.signed M.d sign

structure Report (a b : E → V) (L : Submodule ℚ (E → ℚ)) (t : ℕ) where
  answer : Option (Answer a b L t)
  calls : ℕ

def attempt (L : Submodule ℚ (E → ℚ)) (M : Mapping a b Set.univ (lo t) (hi t)) :=
  let P := paths ℚ (lo t) (hi t) M.d
  let Q := copies L M.steps
  let s := orient P Q
  if h : Q = RationalWall.signed M.d s then
    some (⟨M,s,h⟩ : Answer a b L t)
  else none

def restore (C : Crop a b m) (X : Answer (a ∘ (Subtype.val : C.labels → E))
    (b ∘ Subtype.val) (project L C.labels) t) : Answer a b L t :=
  let N : Mapping a b Set.univ (lo t) (hi t) :=
    ⟨X.M.d,X.M.nodes,Subtype.val ∘ X.M.steps,X.M.vertices,Subtype.val_injective.comp X.M.edges,
      fun _ ↦ Set.mem_univ _,X.M.reads⟩
  ⟨N,X.sign,by
    have eq := X.valid
    change copies (project L C.labels) X.M.steps = _ at eq
    simp only [Replication.copies,Binary.project,← Submodule.map_comp] at eq
    exact eq⟩

/-- Charge one diagonal linear system per edge at a leaf, saturation
and membership tests, basis and branch operations, and two directed
linkage tests in every pass (including the final successful one). -/
def allowance (e n : ℕ) := 32 + e + 2*(4*n^2+1)

def run (ops : Choices) (t : ℕ) (ht : 2 ≤ t) :
    ∀ k : ℕ, ∀ {E V : Type} [Fintype E] {a b : E → V} (L : Submodule ℚ (E → ℚ)),
      Square a b (stage t k) → Report a b L t
  | 0, E, _, _, _, _, L, G =>
    ⟨attempt L (ops.route G),allowance (Fintype.card E) (stage t 0)⟩
  | k+1, E, _, _, a, b, L, G =>
    let n := stage t k
    have pos : 0 < n := by unfold n stage; positivity
    have step : stage t (k+1) = 18*n := by unfold n stage; rw [pow_succ]; ring
    let H : Square a b (18*n) := step ▸ G
    let charge := allowance (Fintype.card E) (stage t (k+1))
    let child (C : Crop a b n) : Report a b L t :=
      let ret := run ops t ht k (project L C.labels) C.grid
      ⟨ret.answer.map (restore C),ret.calls⟩
    if short : modTwo L ≤ WallGraph.graph a b then
      let P := ops.split pos H
      let A := child P.left
      let B := child P.right
      ⟨A.answer.or B.answer,charge + A.calls + B.calls⟩
    else
      let z := ops.outside _ _ short
      let A := child (ops.balance pos H z.val).val
      ⟨A.answer,charge + A.calls⟩

def limit (t k e : ℕ) := (2^(k+1)-1) * allowance e (stage t k)

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3
