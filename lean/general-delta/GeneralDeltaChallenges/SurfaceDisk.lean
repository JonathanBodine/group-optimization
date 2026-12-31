import GeneralDeltaChallenges.SurfaceLanding

/-! # Using a finite presentation in both disk tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Surface

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Traversal PairRepair Transport Angular

variable {E V F I J K M X Y Z : Type} {h m n t k l : ℕ}

open Terrace Journey

def Transfer : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
    Annulus (sub a H) (sub b H) (Sum.elim p y)

def Disk : Prop :=
  ∀ {E V : Type} [Fintype E] [Fintype V] {m n : ℕ} {a b : E → V} {H : Set E}
    {p : Fin (m+1) → V} {y : Fin (n+1) → V} {C : Set (Set E)}, Band a b H p y C →
    ∀ {t k : ℕ} (R : Fin k → Set V), Nest (sub a H) (sub b H) p (Set.range y) R →
    (∀ i, ∃ S ∈ C, vertices a b (S ∩ H) ⊆ R i) →
    Paths (sub a H) (sub b H) p (Set.range y) →
    (m+3)*(t+2) ≤ k → Cylinder.linkedDisk (sub a H) (sub b H) p t

end GroupOptimization.GeneralDeltaIP.Surface
