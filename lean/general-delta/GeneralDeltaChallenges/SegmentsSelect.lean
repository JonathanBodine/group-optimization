import GeneralDeltaChallenges.SegmentsRounds

/-! # Selecting one segment from each parity class -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Segments

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Mates PairDual Track

variable {I J K L R C S T E F V W : Type}
    {a b k m n r s t h d l : ℕ}

def parity (i : Fin (n+1)) : Fin 2 := ⟨i.val % 2,by omega⟩

def Separated : Prop :=
  ∀ {n r d : ℕ} {S T K : Type} {P : Road n S T}
    (L : Plan (rounds P r) K d) (u v : Fin r), path P → u < v →
    (∀ i, L.place (i,u) = L.place (i,v)) →
    ∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
      separate (fun x ↦ (L.pos (side u v x)).val) i j

def Select : Prop :=
  ∀ {n r d k : ℕ} {S T K : Type} {P : Road n S T}
    (L : Plan (rounds P r) K d) (u v : Fin r) (_e : K × Fin 2 ↪ Fin k), u < v →
    (∀ i, L.place (i,u) = L.place (i,v)) → compatible L →
    (∀ i j, i ≠ j → parity i = parity j → L.place (i,u) = L.place (j,u) →
      separate (fun x ↦ (L.pos (side u v x)).val) i j) →
    Nonempty (Layout P k)

end GroupOptimization.GeneralDeltaIP.Segments
