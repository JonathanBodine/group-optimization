import GeneralDeltaChallenges.GridBoundary
import GeneralDeltaChallenges.GridLinks

/-! # Replacing one shore while retaining linkage and exclusion -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

def LiftCut : Prop :=
  ∀ {K X X' Y Z : Type} [Field K] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z),
    cutData A' ⊆ cutData A → ∀ S' : Set (X' ⊕ Y), ∃ S : Set (X ⊕ Y),
      Sum.inr ⁻¹' S = Sum.inr ⁻¹' S' ∧ cutOrder (Trace.glue A B) S ≤ cutOrder (Trace.glue A' B) S'

def LiftMinor : Prop :=
  ∀ {K X X' Y Z I : Type} [Field K]
    (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z)
    (V : Submodule K (I → K)), (∀ H, minorData I A' H ⊆ minorData I A H) →
      HasMinor (Trace.glue A' B) V → HasMinor (Trace.glue A B) V

def LiftLinks : Prop :=
  ∀ {K X X' Y Z : Type} [Field K] [Fintype X] [Fintype X'] [Fintype Y] [Fintype Z]
    (A : Trace.Side K X Z) (A' : Trace.Side K X' Z) (B : Trace.Side K Y Z) (T : Set Y),
    cutData A' ⊆ cutData A →
      FullyLinked (Trace.glue A B) (Sum.inr '' T) → FullyLinked (Trace.glue A' B) (Sum.inr '' T)

def ShortSide : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (q : ℕ), ∃ b : ℕ,
    ∀ {X : Type} [Fintype X] (A : Trace.Side K X (Fin q)),
      ∃ (X' : Type) (_ : Fintype X') (A' : Trace.Side K X' (Fin q)),
        Nat.card X' ≤ b ∧ cutData A' = cutData A ∧ minorData I A' = minorData I A

variable {K I E : Type} [Field K]

structure Fewest [Fintype E] (V : Submodule K (I → K)) (U : Submodule K (E → K))
    (T : Set E) : Prop where
  omitted : ¬ HasMinor U V
  linked : FullyLinked U T
  least : ∀ {F : Type} [Fintype F] (W : Submodule K (F → K)) (R : Set F),
    ¬ HasMinor W V → Nat.card R = Nat.card T → FullyLinked W R → Nat.card E ≤ Nat.card F

def TerminalFree : Prop :=
  ∀ {K I : Type} [Field K] [Fintype K] [Fintype I] (V : Submodule K (I → K))
    (q : ℕ), ∃ b : ℕ, ∀ {E : Type} [Fintype E] (U : Submodule K (E → K)) (T S : Set E),
      Fewest V U T → Disjoint S T → cutOrder U S = q → Nat.card S ≤ b

def FewestControlled : Prop :=
  ∀ {I : Type} [Fintype I] (V : Submodule (ZMod 2) (I → ZMod 2)),
    ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ {E : Type} [Fintype E] (U : Submodule (ZMod 2) (E → ZMod 2)) (T : Set E),
        Fewest V U T → Minimum.Controlled U g

end GroupOptimization.GeneralDeltaIP.Grid
