import GeneralDeltaChallenges.MatesLift

/-! # Subsequence selection with one common header -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mates

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def Words : Prop :=
  ∀ {I : Type} [Fintype I] (n : ℕ → ℕ) (w : ∀ i, Fin (n i) → I),
    ∃ i j, i < j ∧ ∃ e : Fin (n i) ↪o Fin (n j), ∀ x, w i x = w j (e x)

def OrderedWords : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (V : ℕ → Type) [∀ i, Fintype (V i)]
    (pos : ∀ i, V i → ℕ) (w : ∀ i, V i → I) (head : ℕ → J),
    (∀ i, Nonempty (V i)) → (∀ i, Injective (pos i)) →
    ∃ i j, i < j ∧ head i = head j ∧ ∃ e : V i → V j,
      (∀ u v, pos i u < pos i v → pos j (e u) < pos j (e v)) ∧ ∀ x, w i x = w j (e x)

def PairWords : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (n : ℕ → ℕ) (M : ∀ i, Matching (n i)) (k : ℕ)
    (w : ∀ i, First (M i) → I) (head : ℕ → J), (∀ i, (breaks (M i)).ncard ≤ k) →
    ∃ i j, i < j ∧ head i = head j ∧ ∃ (g : Label (n i) → Label (n j))
      (e : First (M i) → First (M j)), Aligned (M i) (M j) g ∧
      ∀ u : First (M i), g u.val = (e u).val ∧ w i u = w j (e u)

end GroupOptimization.GeneralDeltaIP.Mates
