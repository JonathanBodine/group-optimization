import GeneralDeltaChallenges.FlowSearch
import GeneralDeltaChallenges.FlowLengths
import GeneralDeltaChallenges.FlowLong

/-! # The signed path certificate and optimal coverage -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance

open Finset Matrix
open scoped Classical

open FlowPrivate Terminals ResiduePatterns GainGraphs
open GroupSFM GroupSFM.Machine

variable {G : Type} [AddCommGroup G] {g r : ℕ} {J : Instance G}
  {E : Type} {R : J.Roots E} {x y z : J.Word}

def setAside (J : Instance G) (F : Finset (Fin J.s)) (y : J.Word) : J.Word :=
  fun i ↦ if i ∈ F then y i else J.x i

def BoardSound : Prop :=
  ∀ {G E : Type} [AddCommGroup G] {J : Instance G} {R : J.Roots E}
    {H : AddSubgroup G} {A : Atlas J.n G} {d : J.Word}
    {r m B D N : ℕ} {w : Fin m → J.Offer} {τ b : ℚ},
    J.Ready r → Complete w d R A H τ b D N B →
    let Q := board w d
    Q.Ranked ∧ ∀ L, Q.Path Q.first L Q.last →
      J.feasible (J.overlay d (retrieve w L)) ∧
      cost J.T (J.overlay d (retrieve w L)) = cost J.T d + (L.map Q.price).sum

def BoardCovers : Prop :=
  ∀ {G E : Type} [AddCommGroup G] [Fintype G] {J : Instance G} {R : J.Roots E}
    {H : AddSubgroup G} {A : Atlas J.n G} {y : J.Word}
    {r m P M B D N : ℕ} {w : Fin m → J.Offer} {τ b : ℚ}
    {Ls : List (SimpleCycle R.graph)} {W : List (Walk R.graph)}
    {F : Finset (Fin J.s)},
    J.Ready r → Trace R y Ls → A.Good R H b P M B →
    Complete w (J.setAside F y) R A H τ b D N B →
    W.length ≤ M → ((W.flatMap Walk.arcs).map (fun j ↦ 4 * A.len R b j)).sum ≤ M →
    (∀ e ∈ Ls.flatMap (fun c ↦ c.arcs), ∀ s : Bool, (e.1,s) ∈ W.flatMap Walk.arcs) →
    (∀ i ∉ F, y i ≠ J.x i →
      i ∉ J.rare H τ ∧ J.move i (y i) ≠ 0 ∧
      (∀ k, |J.move i (y i) k| ≤ (D : ℤ)) ∧
      (J.weight i (y i) : ℚ) ≤ (b/32)/N ∧
      (J.weight i (J.x i) : ℚ) ≤ (b/32)/N ∧
      ∀ k v a, J.A i k = some (v,a) → J.move i (y i) k ≠ 0 → ∀ s, A.y (v,s) < 1/16) →
    let Q := board w (J.setAside F y)
    ∃ L, Q.Path Q.first L Q.last ∧
      cost J.T (J.setAside F y) + (L.map Q.price).sum ≤ cost J.T y

def FromBoard : Prop :=
  BoardPrice → BoardSearch → BoardSound → BoardCovers → TraceBounds → OptimalTrace →
  Piece → Sparse → RestrictPrice → ChainPrice → OrderPrice

end GroupOptimization.GeneralDeltaIP.Flow.Tables.Instance
