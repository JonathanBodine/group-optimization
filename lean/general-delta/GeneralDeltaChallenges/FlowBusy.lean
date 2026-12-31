import GeneralDeltaChallenges.FlowPiece
import GeneralDeltaChallenges.FlowSeries

/-! # Tables incident to crossed arcs on an ordered boundary -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset GainGraphs
open scoped Classical

variable {G : Type} [AddCommGroup G] {J : Instance G}
  {E : Type} {R : J.Roots E}

def Roots.busy (R : J.Roots E) (W : List (Walk R.graph))
    (X : Finset (State (Fin J.n))) : Finset (Fin J.s) :=
  (((W.flatMap Walk.arcs).filter (fun j ↦ decide (Atlas.crosses R.graph X j))).map
    (fun j ↦ R.table j.1)).toFinset

def FlowBusy : Prop :=
  ∀ {G E : Type} [AddCommGroup G] [Fintype G] {J : Instance G} {R : J.Roots E}
    {W : List (Walk R.graph)} {X : Finset (State (Fin J.n))},
    (R.busy W X).card ≤ Atlas.hits R.graph W X ∧
    ∀ {r : ℕ} {y : J.Word} {L : List (SimpleCycle R.graph)} {i : Fin J.s},
      J.Ready r → Trace R y L →
      (∀ e ∈ L.flatMap (fun C ↦ C.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs) →
      i ∉ R.busy W X →
      (∀ {k l : Fin 3} {v w : Fin J.n} {a b : Bool},
        J.A i k = some (v,a) → J.A i l = some (w,b) →
        J.move i (y i) k ≠ 0 → J.move i (y i) l ≠ 0 →
        ((∀ s, (v,s) ∈ X) ↔ (∀ s, (w,s) ∈ X))) ∧
      ∀ {Y : Finset (State (Fin J.n))} {A : Atlas J.n G} {H : AddSubgroup G}
        {b : ℚ} {π : Fin J.n → G} {σ : G} {U : Fin J.s → Finset (Fin 3)},
        i ∉ R.busy W Y → A.PieceData R H b X Y π σ U →
        (∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → A.Fresh X Y v) →
        ∀ k ∉ U i, J.move i (y i) k = 0

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
