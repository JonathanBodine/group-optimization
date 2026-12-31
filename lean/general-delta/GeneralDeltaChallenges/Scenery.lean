import GeneralDeltaChallenges.ReturnPlace

/-! # Graphs with extra boundary readings and private variables -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Scenery

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Exterior Transport Strip Linkage Cylinder ReturnTest

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

structure Scene (E V : Type) where
  a : E → V
  b : E → V
  graph : Set E
  rim : Set V
  extra : Bits V →ₗ[ZMod 2] Bits E
  hidden : Space E
  quiet : ∀ x, ∀ e ∈ graph, extra x e = 0
  privateZero : ∀ z ∈ hidden, ∀ e ∈ graph, z e = 0
  outside : ∀ (x : Bits V) (c : ZMod 2), (∀ v ∈ rim, x v = c) → extra x = 0

def wave (G : Scene E V) (A : Set E) (x : Bits V) (z : Bits E) : Bits E :=
  fun e ↦ if e ∈ A then x (G.a e) + x (G.b e) else G.extra x e + z e

def input (G : Scene E V) (A : Set E) (i : F → E) (p : M → V) :
    Bits V × G.hidden →ₗ[ZMod 2] Bits (F ⊕ M) where
  toFun x := Sum.elim (wave G A x.1 x.2.val ∘ i) (x.1 ∘ p)
  map_add' x y := by
    funext j
    cases j <;> simp [wave]
    split <;> abel
  map_smul' c x := by
    funext j
    cases j <;> simp [wave]
    split <;> simp [mul_add]

def view (G : Scene E V) (A : Set E) (i : F → E) (p : M → V) :=
  LinearMap.range (input G A i p)

def total (G : Scene E V) :=
  domain (view G G.graph id (id : V → V))

def ViewSpec : Prop :=
  ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V)
    (u : Bits F) (y : Bits M), Sum.elim u y ∈ view G A i p ↔
    ∃ x z, z ∈ G.hidden ∧ wave G A x z ∘ i = u ∧ x ∘ p = y

def TotalSpec : Prop :=
  ∀ {E V : Type} (G : Scene E V) (u : Bits E),
    u ∈ total G ↔ ∃ x z, z ∈ G.hidden ∧ wave G G.graph x z = u

def ViewInputs : Prop :=
  ∀ {E V F M : Type} (G : Scene E V) (A : Set E) (i : F → E) (p : M → V),
    translation (view G A i p) ∧ (Injective p → freeInput (view G A i p))

def FromDisplay : Prop :=
  ∀ {E V J : Type} [Nonempty V] (U : Space E) (i : J → E) (a b : J → V) (P : Set V),
    Injective i → Compass.Reads U i a b P →
      ∃ G : Scene E V, total G = U ∧ G.a ∘ i = a ∧ G.b ∘ i = b ∧
        G.graph = Set.range i ∧ G.rim = P

end GroupOptimization.GeneralDeltaIP.Scenery
