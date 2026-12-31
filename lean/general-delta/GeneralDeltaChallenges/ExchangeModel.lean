import GeneralDeltaChallenges.ExchangeFactor

/-! # Recognizing a spanning system after the path exchange -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

variable [Fintype F] [Fintype E] [Fintype J]

def IndependentSteps (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)) :=
  ∀ t : J → ℚ, ∃ w ∈ off F (Steps D) ℚ (dual L) H, along F ℚ D f w ∘ s = t

def Rows (a z : E → V) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E)
    (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ) :=
  ∀ w ∈ off F (Steps D) ℚ (dual L) H, ∀ v, rhs F ℚ a z D f w v = ∑ j, along F ℚ D f w (s j) * C j v

def Constraint : Prop :=
  ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
    (s : J → Fin (D f+1))
    (u : Survive V D f → ℚ) (x : J → ℚ),
    Sum.elim (diff ℚ (first a D f) (last z D f) u) x ∈ exchange L H f s ↔
      ∀ w ∈ off F (Steps D) ℚ (dual L) H,
        (along F ℚ D f w ∘ s) ⬝ᵥ x = rhs F ℚ a z D f w ⬝ᵥ u

def Telescopes : Prop :=
  ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
    (s : J → Fin (D f+1)), Injective s → copies L Sum.inr = paths ℚ a z D →
    ∀ y ∈ exchange L H f s,
    ∃ u : Survive V D f → ℚ, y ∘ Sum.inl = diff ℚ (first a D f) (last z D f) u ∧
      (∑ j, y (.inr j)) = u (.inl (z f)) - u (.inl (a f))

def ToModel : Prop :=
  ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
    (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
    Injective s → copies L Sum.inr = paths ℚ a z D → IndependentSteps L H f s →
    Rows a z L H f s C →
      Neutral C ∧ exchange L H f s =
        model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C

def SumRule : Prop :=
  ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
    (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
    Injective s → copies L Sum.inr = paths ℚ a z D → Bypass a z f →
    exchange L H f s = model (source a (shorten D f)) (target z (shorten D f)) (direct D f) C →
      ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) → ∑ j, C j v = 0

def Witness : Prop :=
  ∀ {F E V J : Type} [Fintype F] [Fintype E] [Fintype V] [Fintype J]
    (a z : E → V) (D : E → ℕ) (f : E) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F)
    (s : J → Fin (D f+1)) (C : J → Survive V D f → ℚ),
    Rows a z L H f s C → ∀ v, v ≠ .inl (a f) → v ≠ .inl (z f) →
      oddAt (source a D) (target z D) (dual L) H (nodes V D f v) → detected C v

end GroupOptimization.GeneralDeltaIP.PathExchange
