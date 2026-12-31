import GeneralDeltaChallenges.MatesSynchronize

/-! # Transporting endpoint values across an embedding -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def RestrictValues : Prop :=
  ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
    Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
    ∀ v t z, joined N g v → accepts N E v t z → accepts M D (v ∘ g) t z

def LiftValues : Prop :=
  ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
    Embeds M N D E g → (∀ i, ¬primary N i → E.weight i = 0) →
    ∀ u t z, accepts M D u t z → ∃ v, v ∘ g = u ∧ joined N g v ∧ accepts N E v t z

def Vanish : Prop :=
  ∀ {S T : Type} {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m},
    Embeds M N D E g → ∀ v t, joined N g v → v ∘ g = 0 →
    accepts N E v t 0 → (∀ i, E.shift i t 0 = 0) → v = 0

end GroupOptimization.GeneralDeltaIP.Mates
