import GeneralDeltaChallenges.FlowAtlas
import GeneralDeltaChallenges.FlowRestrict

/-! # One signed correction and one mask per ordered piece -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset GainGraphs GroupSFM GroupSFM.Machine
open scoped Classical

namespace Atlas

variable {G : Type} [AddCommGroup G] {J : Instance G} {E : Type}
  {n : ℕ}

def Fresh (A : Atlas n G) (X Y : Finset (State (Fin n))) (v : Fin n) :=
  (∀ a, (v,a) ∈ X) ∧ ¬ (∀ a, (v,a) ∈ Y) ∧ ∀ a, A.y (v,a) < 1/16

structure PieceData (A : Atlas J.n G) (R : J.Roots E) (H : AddSubgroup G) (b : ℚ)
    (X Y : Finset (State (Fin J.n))) (π : Fin J.n → G) (σ : G)
    (U : Fin J.s → Finset (Fin 3)) : Prop where
  slots : ∀ i k, k ∈ U i → ∃ v s, J.A i k = some (v,s) ∧ A.Fresh X Y v
  covers : ∀ u, A.Fresh X Y (R.dart u).tail.1 → A.Fresh X Y (R.dart u).head.1 →
    (∀ a, ¬ crosses R.graph X (u,a)) → (∀ a, ¬ crosses R.graph Y (u,a)) →
    R.plus u ∈ U (R.table u) ∧ R.minus u ∈ U (R.table u)
  corrected : ∀ τ : ℚ, b ≤ τ →
    J.corrected (univ \ J.rare H τ) U π σ (b/32) H

end Atlas

def Piece : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] {g : ℕ} (e : Fin g ≃ G)
    (H : AddSubgroup G) (P M B : ℕ)
    {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {E : Ω → Type}
    {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G} {b : Ω → ℚ}
    {X Y : ∀ i, Finset (State (Fin (J i).n))},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ (A i).input e) →
    BitData src (fun i ↦ (Atlas.number (J i).n).bits (X i)) →
    BitData src (fun i ↦ (Atlas.number (J i).n).bits (Y i)) →
    (∀ i, (J i).Ready r) → (∀ i, (R i).Full) → (∀ i, 0 < b i) →
    (∀ i, (A i).Good (R i) H (b i) P M B) → (∀ i, (A i).Edge (X i) (Y i)) →
    ∃ (π : ∀ i, Fin (J i).n → G) (σ : Ω → G) (U : ∀ i, Fin (J i).s → Finset (Fin 3)),
      BitData src (fun i ↦ .labels e (π i)) ∧ BitData src (fun i ↦ .groupIndex e (σ i)) ∧
      BitData src (fun i ↦ .vec (J i).s fun j ↦ .mask (U i j)) ∧
      ∀ i, (A i).PieceData (R i) H (b i) (X i) (Y i) (π i) (σ i) (U i)

end GroupOptimization.GeneralDeltaIP.Flow.Tables
