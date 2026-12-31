import GeneralDeltaChallenges.MatesTransport
import GeneralDeltaChallenges.SignalRouting

/-! # Compressing matched paths into smaller systems -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def diagonal (v : Bits (Label n)) := ∀ i, v (i,false) = v (i,true)

def Diagonal : Prop :=
  ∀ {S T : Type} [Fintype T] {n : ℕ} (P : Road n S T) x z,
    diagonal (ends P x z) ↔ x = 0

def Correspondence : Prop :=
  ∀ {n m : ℕ} {M : Matching n} {N : Matching m} {g : Label n → Label m},
    Aligned M N g → ∃ A : Routing m (n+1), ∀ v, meets A v ↔ joined N g v ∧ diagonal (v ∘ g)

def Compression : Prop :=
  ∀ {S T : Type} [Fintype T] {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m}
    {P : Road n S T} {Q : Road m S T}, Embeds M N D E g → Encodes P M D → Encodes Q N E →
    ∃ A : Routing m (n+1), solves Q A

def NoGrowth : Prop :=
  ∀ {S T : Type} [Fintype T] {n m d : ℕ} {M : Matching n} {N : Matching m}
    {D : Book n S T d} {E : Book m S T d} {g : Label n → Label m}
    {P : Road n S T} {Q : Road m S T}, Embeds M N D E g → Encodes P M D → Encodes Q N E →
    path Q → admissible Q → m ≤ n

end GroupOptimization.GeneralDeltaIP.Mates
