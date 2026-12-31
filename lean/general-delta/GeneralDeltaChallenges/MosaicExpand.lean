import GeneralDeltaChallenges.PruneGrid
import GeneralDeltaChallenges.FocusGraph

/-! # Many interchangeable representatives of every label in a minor -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mosaic

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block Grid Prune

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {p : E → C} {f : I → E} {x : Bits E} {n k m d b : ℕ}

def expansion (X : Space I) (d : ℕ) : Space (I × Fin d) :=
  Replication.copies X Prod.fst

def ExpandGrids : Prop :=
  ∀ m d : ℕ, ∃ n : ℕ, 100 ≤ n ∧ HasMinor (gradient n) (expansion (gradient m) d) ∧
    HasMinor (cone n) (expansion (cone m) d)

def Spread : Prop :=
  ∀ {I C : Type} [Fintype I] (b d : ℕ) (tag : I × Fin d → C),
    (∀ c, (fiber tag c).ncard ≤ b) → Fintype.card I * b < d →
    ∃ a : I → Fin d, Injective (fun i ↦ tag (i,a i))

def Marking (U : Space E) (X : Space I) (p : E → C) :=
  ∃ (P : Set E) (f : I → E), Injective (p ∘ f) ∧ (∀ i, f i ∉ P) ∧ pinRead U P f = X

def ThinMarks : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (p : E → C) (b d : ℕ),
    HasMinor U (expansion X d) → (∀ c, (fiber p c).ncard ≤ b) →
    Fintype.card I * b < d → Marking U X p

def Live (X : Space I) := ∀ i, ∃ x ∈ X, x i ≠ 0

def Free (U : Space E) (p : E → C) := ∀ c, project U (fiber p c) = ⊤

def FreeMarks : Prop :=
  ∀ {E I C : Type} [Fintype E] [Fintype I] (U : Space E) (X : Space I) (p : E → C),
    Live X → Marking U X p →
      ∃ S : Set E, Free (project U S) (p ∘ Subtype.val) ∧ HasMinor (project U S) X

end GroupOptimization.GeneralDeltaIP.Mosaic
