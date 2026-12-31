import GeneralDeltaChallenges.CliqueGains

/-! # Preserving a specified subclique with distinct cells -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Clique

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {E M C : Type} {U W A : Space E} {S P : Set E} {n k b l : ℕ}

def onEdges {s : ℕ} (a : Fin s ↪o Fin n) (e : Edge s) : Edge n :=
  ⟨(a e.val.1, a e.val.2), a.strictMono e.property⟩

def Rainbow : Prop :=
  ∀ s l : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {C : Type} (tag : Edge n → C),
    (∀ c, (tag ⁻¹' {c}).ncard ≤ l) → ∃ a : Fin s ↪o Fin n, Injective (tag ∘ onEdges a)

def Survives : Prop :=
  ∀ {E : Type} [Fintype E] (U W : Space E) (n s k : ℕ) (q : Edge n → E) (P : Set E),
    s + k ≤ n → Specified U q P → W ≤ U → distance U W ≤ k →
      ∃ a : Fin s ↪o Fin n, Specified W (q ∘ onEdges a) P

def MarkedSurvival : Prop :=
  ∀ s l k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E C : Type} [Fintype E]
    (U W : Space E) (q : Edge n → E) (P : Set E) (tag : E → C),
    Specified U q P → W ≤ U → distance U W ≤ k → Pair.Marked tag (Set.range q) l →
    ∃ a : Fin s ↪o Fin n, Specified W (q ∘ onEdges a) P ∧ Injective (tag ∘ q ∘ onEdges a)

end GroupOptimization.GeneralDeltaIP.Clique
