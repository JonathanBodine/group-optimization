import GeneralDeltaChallenges.Branches
import GeneralDeltaIP.Cap.Duality

/-! # A consistent branch determines the comparison equations -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Gain.Branches

open Binary Matrix Saturation

variable {N j : ℕ} {L R : Submodule ℚ (Fin N → ℚ)} {P : Matrix (Fin j) (Fin N) ℤ}

theorem agree_rat (hs : L ⊔ Cap.rowSpace P = L ⊔ R) {x y : Fin N → ℚ}
    (hl : x - y ∈ dual L)
    (hp : (P.map (Int.castRingHom ℚ)) *ᵥ x = (P.map (Int.castRingHom ℚ)) *ᵥ y) :
    x - y ∈ dual R := by
  apply dual_antitone (le_sup_right : R ≤ L ⊔ R)
  rw [← hs, dual_sup, Submodule.mem_inf, Cap.dual_rowSpace, LinearMap.mem_ker,
    mulVecLin_apply, mulVec_sub, hp, sub_self]
  exact ⟨hl, rfl⟩

theorem agree (hs : L ⊔ Cap.rowSpace P = L ⊔ R) (x y : Fin N → ℤ)
    (hl : x - y ∈ integralPoints (dual L)) (hp : P *ᵥ x = P *ᵥ y) :
    x - y ∈ integralPoints (dual R) := by
  change (fun i => ((x - y) i : ℚ)) ∈ dual L at hl
  change (fun i => ((x - y) i : ℚ)) ∈ dual R
  simp only [Pi.sub_apply, Int.cast_sub] at hl ⊢
  refine agree_rat hs (x := fun i => (x i : ℚ)) (y := fun i => (y i : ℚ)) hl ?_
  funext i
  exact ((Int.castRingHom ℚ).map_mulVec P x i).symm.trans
    ((congrArg (Int.castRingHom ℚ) (congrFun hp i)).trans
      ((Int.castRingHom ℚ).map_mulVec P y i))

end GroupOptimization.GeneralDeltaIP.Gain.Branches
