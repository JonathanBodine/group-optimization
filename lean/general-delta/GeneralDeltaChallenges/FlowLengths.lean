import GeneralDeltaChallenges.FlowSeries
import GeneralDeltaChallenges.FlowAtlas
import GeneralDeltaChallenges.FlowRestrict

/-! # Uniform bounds for an optimal trace and its reflected reverse -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs
open scoped Classical

def TraceBounds : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], ∃ D : ℕ,
    ∀ P C U N : ℕ, 0 < C → 0 < U → 0 < N → ∃ M L : ℕ,
    ∀ {r B : ℕ} {J : Instance G} {E : Type} {R : J.Roots E}
      {A : Atlas J.n G} {H : AddSubgroup G} {t : ℤ}
      {y : J.Word} {Ls : List (SimpleCycle R.graph)},
    J.Ready r → Instance.Trace R y Ls → 0 < t →
    2 * J.q.R ≤ J.excess y → J.excess y ≤ t → t ≤ 4 * J.excess y →
    let τ := (t : ℚ) / U
    let b := τ / C
    A.Good R H b P M B → (J.rare H τ).card ≤ (Fintype.card G)^2 →
    ∃ (W : List (Walk R.graph)) (F : Finset (Fin J.s)),
      W.length ≤ M ∧ ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M ∧
      (∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs) ∧
      F.card ≤ L ∧ ∀ i ∉ F, y i ≠ J.x i →
        i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
        (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
        (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
        (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
        ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16

end GroupOptimization.GeneralDeltaIP.Flow.Tables
