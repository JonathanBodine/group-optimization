import GeneralDeltaChallenges.LayerBonus
import GeneralDeltaChallenges.MotionBox
import GeneralDeltaChallenges.BitPrograms

/-! # Trial lists covering all label tables for a bounded farm -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open GroupSFM.Machine

def Farm.Covers {n s m : ℕ} (F : Farm n s) (g : ℕ) (y : Fin m → Fin n → ℤ) :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H], Fintype.card H ≤ g →
    ∀ (l : Fin s → (Fin 3 → ℤ) → H) (x : Fin n → ℤ), F.Legal x → (∀ i, x i % 2 = 0) →
    ∃ j, F.Legal (y j) ∧ ∃ b : Fin n → Bool,
      let u := fun i ↦ 2 * roundAt (y j) b i
      F.Legal u ∧ mark F.path l u = mark F.path l x ∧ F.score x ≤ F.score u

def FarmTrials : Prop :=
  ∀ (g : ℕ) {Ω : Type} {src : Ω → Value} {n s B : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ .idx (B i)) → (∀ i, (F i).Valid) → (∀ i, (F i).Limits (B i)) →
    ∃ (m : Ω → ℕ) (y : ∀ i, Fin (m i) → Fin (n i) → ℤ),
      BitData src (fun i ↦ .vec (m i) fun j ↦ .integerVector (y i j)) ∧
      ∀ i, (F i).Covers g (y i)

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
