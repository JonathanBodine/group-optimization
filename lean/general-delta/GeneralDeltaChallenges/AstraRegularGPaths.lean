import GeneralDeltaChallenges.OddPathPacking

/-! # Group-labelled paths with their exact vertex sets -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen

open Finset Function
open scoped Classical

/-- Multiple gains between a pair are allowed. Loops are immaterial for simple paths. -/
structure Net (Γ V : Type) [AddCommGroup Γ] where
  adj : V → V → Γ → Prop
  symm : ∀ ⦃x y b⦄, adj x y b → adj y x (-b)
  ne : ∀ ⦃x y b⦄, adj x y b → x ≠ y

variable {Γ V : Type} [AddCommGroup Γ]

abbrev Cost (Γ V : Type) := V → V → Γ → ℕ

/-- The last argument records the cost with respect to an arbitrary
directed edge cost function. -/
inductive Trip (G : Net Γ V) (w : Cost Γ V) : V → V → Γ → Set V → ℕ → Prop
  | nil (x : V) : Trip G w x x 0 {x} 0
  | step {x y z b c S d} (adj : G.adj x y b) (away : x ∉ S)
      (tail : Trip G w y z c S d) : Trip G w x z (b+c) (insert x S) (w x y b + d)

def Path (G : Net Γ V) (x y : V) (b : Γ) (S : Set V) := Trip G 0 x y b S 0

def Joined (G : Net Γ V) (B : Set V) (x y : V) := ∃ b S, S ⊆ B ∧ Path G x y b S

def Connected (G : Net Γ V) (B : Set V) := ∀ x ∈ B, ∀ y ∈ B, Joined G B x y

def Odd (G : Net Γ V) (T S : Set V) := ∃ x ∈ T, ∃ y ∈ T, ∃ b : Γ, b ≠ 0 ∧ Path G x y b S

def Packing : Prop :=
  ∀ {Γ V : Type} [AddCommGroup Γ] [Fintype V] (G : Net Γ V) (T : Set V) (k : ℕ),
    (∃ S : Fin k → Set V, (∀ i, Odd G T (S i)) ∧ Pairwise (fun i j ↦ Disjoint (S i) (S j))) ∨
    ∃ H : Set V, H.ncard < 2*k ∧ ∀ S, Odd G T S → ¬ Disjoint S H

end GroupOptimization.GeneralDeltaIP.Astra.Regular.Geelen
