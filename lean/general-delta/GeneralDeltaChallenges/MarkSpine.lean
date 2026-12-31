import GeneralDeltaChallenges.MarkAnchor

/-! # A path meeting all large connected sets outside the sample -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Mark

open Finset Matrix Module Binary Function Block Wing
open scoped Classical

variable {ι C V : Type} {m : ℕ}

def Line (G : Ends ι V) (E : Set ι) (l : Fin m → V) : Prop :=
  Injective l ∧ ∀ i j : Fin m, i.val + 1 = j.val → Near G E (l i) (l j)

structure Spine [Fintype C] (G : Ends ι V) (e : C → Fin 3 → ι)
    (p : C → V) (D : Set ι) (l : Fin m → V) : Prop where
  line : Line G Dᶜ l
  avoid : Disjoint (Set.range l) (border G D)
  hits : ∀ K, Disjoint K (border G D) → Joined G Dᶜ K → Big e p D K →
    ∃ i, l i ∈ K

def FindSpine : Prop :=
  ∀ {ι C V : Type} [Fintype V] [Fintype C] (G : Ends ι V)
    (e : C → Fin 3 → ι) (p : C → V) (D : Set ι),
    (∃ K, Disjoint K (border G D) ∧ Joined G Dᶜ K ∧ Big e p D K) →
      ∃ (m : ℕ) (l : Fin m → V), Spine G e p D l

end GroupOptimization.GeneralDeltaIP.Mark
