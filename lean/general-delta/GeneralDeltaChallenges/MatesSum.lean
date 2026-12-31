import GeneralDeltaChallenges.MatesBase

/-! # Prefix sums and cancellation between retained labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def prefixAt [AddCommMonoid V] (A : Fin n → V) (i : Fin n) :=
  ∑ j, if j < i then A j else 0

def GapSum : Prop :=
  ∀ {I V : Type} [AddCommGroup V] {n m : ℕ} (e : Fin (n+1) → Fin (m+1))
    (A : Fin (n+1) → I → V) (B : Fin (m+1) → I → V) (u : Fin (m+1) → I),
    StrictMono e → (∀ i, A i = B (e i)) →
    (∀ i, prefixAt A i = prefixAt B (e i)) → (∑ i, A i) = (∑ j, B j) →
    (∀ j : Fin m, j.succ ∉ Set.range e → u j.castSucc = u j.succ) →
      (∑ j, B j (u j)) = ∑ i, A i (u (e i))

end GroupOptimization.GeneralDeltaIP.Mates
