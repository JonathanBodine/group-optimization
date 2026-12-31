import GeneralDeltaChallenges.FlowAtlas
import GeneralDeltaChallenges.FlowPartition

/-! # Pricing a positive gap via an ordered quotient lift -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Tables

open Finset Matrix
open scoped Classical

open GroupSFM GroupSFM.Machine

def OrderPrice : Prop :=
  ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G)
    (P C U : ℕ), 0 < C → 0 < U → ∃ M : ℕ, ∀ (B : ℕ) (H : AddSubgroup G), H ≠ ⊤ →
    (∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
    ∀ {Ω : Type} {src : Ω → Value} {J : Ω → Instance G} {t : Ω → ℤ}
      {E : Ω → Type} {R : ∀ i, (J i).Roots (E i)} {A : ∀ i, Atlas (J i).n G},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) →
    BitData src (fun i ↦ (J i).input e) → BitData src (fun i ↦ .rat (t i)) →
    BitData src (fun i ↦ (A i).input e) →
    (∀ i, (J i).Ready r) → (∀ i, 0 < t i) → (∀ i, (R i).Full) →
    (∀ i, (A i).Good (R i) H ((t i : ℚ) / U / C) P M B) →
    ∃ (yes : Ω → Prop) (y : ∀ i, (J i).Word),
      BitData src (fun i ↦ output (J i).T (yes i) (y i)) ∧
      ∀ i, (yes i → (J i).feasible (y i)) ∧
        ∀ z, (J i).optimal z → 2 * (J i).q.R ≤ (J i).excess z →
          (J i).excess z ≤ t i → t i ≤ 4 * (J i).excess z →
          ((J i).rare H ((t i : ℚ) / U)).card ≤ (Fintype.card G)^2 →
          yes i ∧ cost (J i).T (y i) ≤ cost (J i).T z

def FromOrder : Prop :=
  CutPrice → CheapRepair → AtlasPrice → OrderPrice →
    ∀ (r : ℕ) {G : Type} [AddCommGroup G] [Fintype G] {g : ℕ} (e : Fin g ≃ G),
      (∀ u, u < r → FixedPrice u e) →
      (∀ (H : AddSubgroup G), H ≠ ⊤ → ∀ {k : ℕ} (u : Fin k ≃ H), FixedPrice r u) →
      GapPrice r e

end GroupOptimization.GeneralDeltaIP.Flow.Tables
