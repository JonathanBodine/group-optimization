import GeneralDeltaChallenges.Farm
import GeneralDeltaChallenges.BitPrograms
import GeneralDeltaChallenges.OptionalLP

/-! # Unlabelled optimization over a doubled height box -/

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open GroupSFM.Machine

namespace Farm

variable {n s : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ)

def inBox (y : Fin n → ℤ) := F.Legal y ∧ ∀ j, lo j ≤ y j ∧ y j ≤ hi j

def Separates := ∀ y z, F.Legal y → F.Legal z →
  (∀ j, lo j ≤ y j ∧ y j ≤ hi j) → (∀ j, lo j ≤ z j ∧ z j ≤ hi j) →
  F.tilted w m y = F.tilted w m z → y = z

def Opt (y : Fin n → ℤ) :=
  F.inBox lo hi y ∧ ∀ z, F.inBox lo hi z → F.tilted w m z ≤ F.tilted w m y

end Farm

def FarmLP : Prop :=
  ∀ {Ω : Type} {src : Ω → Value} {n s : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
    {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ},
    BitData src (fun _ ↦ .pair (.idx 1) (.rat 1)) → BitData src (fun i ↦ (F i).input) →
    BitData src (fun i ↦ .integerVector (lo i)) → BitData src (fun i ↦ .integerVector (hi i)) →
    BitData src (fun i ↦ .integerVector (w i)) → BitData src (fun i ↦ .rat (m i)) →
    (∀ i, (F i).Valid) → (∀ i, 0 < m i) → (∀ i, (F i).Separates (lo i) (hi i) (w i) (m i)) →
    ∃ (flag : Ω → Bool) (y : ∀ i, Fin (n i) → ℤ),
      BitData src (fun i ↦ .pair (.bit (flag i)) (.integerVector (y i))) ∧
      ∀ i, (flag i = true ↔ ∃ z, (F i).inBox (lo i) (hi i) z) ∧
        (flag i = true → (F i).Opt (lo i) (hi i) (w i) (m i) (y i))

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
