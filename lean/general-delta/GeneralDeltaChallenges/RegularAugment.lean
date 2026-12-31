import GeneralDeltaChallenges.RegularCuts
import GeneralDeltaChallenges.WingPartition

/-! # Adding copies of boundary readings to a regular projection -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Binary
open scoped Classical

def marking {n p : ℕ} (S : Finset (Fin n))
    (f : Fin p → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (↥S ⊕ Fin p → ZMod 2) where
  toFun x := Sum.elim (fun i : ↥S ↦ x i) (fun j ↦ f j x)
  map_add' x y := by
    funext i
    cases i <;> simp
  map_smul' a x := by
    funext i
    cases i <;> simp

def Augment : Prop :=
  ∀ {n p : ℕ} (W : Space n) (S : Finset (Fin n))
    (f : Fin p → ((Fin n → ZMod 2) →ₗ[ZMod 2] ZMod 2)),
    Regular W → order W S ≤ 2 →
    (order W S = 2 → ThreeConnected W ∧ 4 ≤ Sᶜ.card) →
    (∀ x ∈ W, (∀ i, f i x = 0) ↔
      restrictCoords (ZMod 2) (↑S : Set (Fin n)) x ∈ sectionSpace W (↑S : Set (Fin n))) →
    Regular (W.map (marking S f))

end GroupOptimization.GeneralDeltaIP.RecoverRegular
