import GeneralDeltaChallenges.MatesDefect

/-! # Using boundedly many representatives for the remaining parameters -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def describes [Fintype T] (P : Road n S T) (M : Matching n) (w : Label n → Bits (Fin d)) :=
  ∀ y : Bits (Label n), paired M y ∧ balance w y = 0 ↔
    ∃ x, defect P M x = 0 ∧ ends P x 0 = y

def Describe : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n),
    (Set.range (defect P M)).ncard ≤ d →
    ∃ w : Label n → Bits (Fin d), (∀ i, ¬primary M i → w i = 0) ∧ describes P M w

def bookOf [Fintype T] (P : Road n S T) (w : Label n → Bits (Fin d))
    (f : Fin d → Bits (Fin (n+1))) : Book n S T d :=
  ⟨w,(fun i t z ↦ ends P (f t) z i),(fun t ↦ evaluate P.out (f t)),fun t ↦ decide (f t = 0)⟩

def BuildBook : Prop :=
  ∀ {S T : Type} [Fintype S] [Fintype T] {n d : ℕ} (P : Road n S T) (M : Matching n)
    (w : Label n → Bits (Fin d)) (f : Fin d → Bits (Fin (n+1))),
    (∀ i, ¬primary M i → w i = 0) → describes P M w →
    (∀ x, ∃ t, defect P M (f t) = defect P M x) → (∀ t, defect P M (f t) = 0 → f t = 0) →
    Encodes P M (bookOf P w f)

end GroupOptimization.GeneralDeltaIP.Mates
