import GeneralDeltaChallenges.InteriorStars
import GeneralDeltaChallenges.GridBoundary

/-! # An actual grid on the original marked edges after contraction -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

def join (a z : E → V) (e : E) (v w : V) :=
  (a e = v ∧ z e = w) ∨ (a e = w ∧ z e = v)

def Draws (a z : E → V) (m : ℕ) :=
  ∃ (l : Edge m → E) (t : Vertex m → V), Injective l ∧ Injective t ∧
    ∀ e, join a z (l e) (t (left e)) (t (right e))

def Draw : Prop :=
  ∀ {m : ℕ} {V : Type} (a z : Edge (m+4) → V),
    LinearMap.range (Clique.cuts a z) = Grid.gradient (m+4) → Draws a z m

def ThinGraph (a z : E → V) :=
  (∀ e, a e ≠ z e) ∧ ∀ v, {e | a e = v ∨ z e = v}.ncard ≤ 3

def Embedded (a z : E → V) (X : Space I) :=
  ∃ l : I → E, Injective l ∧ ThinGraph (a ∘ l) (z ∘ l) ∧
    X = LinearMap.range (Clique.cuts (a ∘ l) (z ∘ l))

def Flexible (X : Space I) (m : ℕ) :=
  ∃ l : I → Edge m, Injective l ∧ ThinGraph (left ∘ l) (right ∘ l) ∧
    X = copies (gradient m) l

def ThinInside : Prop :=
  ∀ {E I V : Type} [Fintype I] (a z : E → V) (m : ℕ) (X : Space I),
    Draws a z m → Flexible X m → Embedded a z X

def signatures (a z : E → V) (P : Set E) (v : V) :
    Bits {u : Bits V // ∀ e ∈ P, Clique.cuts a z u e = 0} := fun u ↦ u.val v

def Contract : Prop :=
  ∀ {E I V : Type} (a z : E → V) (P : Set E) (f : I → E),
    let q := signatures a z P
    pinRead (LinearMap.range (Clique.cuts a z)) P f =
      LinearMap.range (Clique.cuts (q ∘ a ∘ f) (q ∘ z ∘ f)) ∧
    ∀ e ∈ P, q (a e) = q (z e)

end GroupOptimization.GeneralDeltaIP.Interior
