import GeneralDeltaChallenges.ExchangeStep

/-! # The rational minor that keeps the independent steps -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ} {s : J → Fin (D f + 1)} {H : Set F}
    {L : Submodule ℚ (F ⊕ Steps D → ℚ)}

def select (D : E → ℕ) (f : E) (s : J → Fin (D f+1)) : Kept D f ⊕ J → Steps D :=
  Sum.elim (other D f) (onPath D f ∘ s)

variable [Fintype F] [Fintype E] [Fintype J]

def exchange (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)) :=
  dual (copies (off F (Steps D) ℚ (dual L) H) (Sum.inr ∘ select D f s))

def MinorStep : Prop :=
  ∀ {F E J : Type} [Fintype F] [Fintype E] [Fintype J]
    (D : E → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)),
    Injective s → HasMinor L (exchange L H f s)

def StepWord : Prop :=
  ∀ {F E J : Type} [Fintype F] [Fintype E] [Fintype J]
    (D : E → ℕ) (L : Submodule ℚ (F ⊕ Steps D → ℚ)) (H : Set F) (f : E) (s : J → Fin (D f+1)),
    Injective s → ∀ x ∈ exchange L H f s,
    ∃ y ∈ copies L (Sum.inr : Steps D → F ⊕ Steps D),
      y ∘ other D f = x ∘ Sum.inl ∧
      (∑ i, y (onPath D f i)) = ∑ j, x (.inr j)

end GroupOptimization.GeneralDeltaIP.PathExchange
