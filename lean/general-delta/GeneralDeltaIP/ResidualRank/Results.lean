import GeneralDeltaChallenges.RankLift

/-!
# A row dependence lowers the gain rank

Parametrize the joint space by the top row space and the coefficients
of the gain rows. A nonzero coefficient vector producing a top row
gives a nonzero kernel element in this parametrization.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap

variable {N h r : ℕ}

private theorem strict_range {E G : Type} [AddCommGroup E] [Module ℚ E]
    [Module.Finite ℚ E] [AddCommGroup G] [Module ℚ G]
    (g : E →ₗ[ℚ] G) {z : E} (hz : z ∈ LinearMap.ker g) (hne : z ≠ 0) :
    finrank ℚ (LinearMap.range g) < finrank ℚ E := by
  have : Nontrivial (LinearMap.ker g) :=
    ⟨⟨⟨z, hz⟩, 0, fun e ↦ hne (congrArg Subtype.val e)⟩⟩
  have hker : 0 < finrank ℚ (LinearMap.ker g) := Module.finrank_pos
  exact (Nat.lt_add_of_pos_right hker).trans_eq g.finrank_range_add_finrank_ker

private theorem rank_drop (U : Submodule ℚ (Fin N → ℚ))
    (f : (Fin r → ℚ) →ₗ[ℚ] (Fin N → ℚ)) {c : Fin r → ℚ} (hc : c ≠ 0) (dep : f c ∈ U) :
    finrank ℚ ↥(U ⊔ LinearMap.range f) - finrank ℚ U < r := by
  let g := U.subtype.coprod f
  let z : U × (Fin r → ℚ) := (⟨-f c, U.neg_mem dep⟩, c)
  have hz : z ∈ LinearMap.ker g := neg_add_cancel (f c)
  have hne : z ≠ 0 := fun e ↦ hc (congrArg Prod.snd e)
  have hr : 0 < r := by
    obtain ⟨i, _⟩ := Function.ne_iff.mp hc
    exact Nat.zero_lt_of_lt i.isLt
  have dim := strict_range g hz hne
  have range : LinearMap.range g = U ⊔ LinearMap.range f := by
    unfold g
    rw [LinearMap.range_coprod, U.range_subtype]
  rw [range, finrank_prod, finrank_pi, Fintype.card_fin] at dim
  omega

/-- A nontrivial integral combination of gain rows in the rational top
row space forces rank loss on the retained columns. -/
theorem gainRank_lt {T : Matrix (Fin h) (Fin N) ℤ} {W : Matrix (Fin r) (Fin N) ℤ}
    (F : Finset (Fin N)) (a : Fin r → ℤ) (ha : a ≠ 0)
    (dep : (fun i ↦ ((a ᵥ* W) (F.orderEmbOfFin rfl i) : ℚ)) ∈ rowSpace (restrictCols F T)) :
    gainRank T W F < r := by
  let c : Fin r → ℚ := fun i ↦ (a i : ℚ)
  have hc : c ≠ 0 := by
    intro e
    apply ha
    funext i
    have hi : (a i : ℚ) = 0 := congrFun e i
    exact_mod_cast hi
  let A := (restrictCols F W).map (Int.castRingHom ℚ)
  have eq : rowSpace (restrictCols F W) = LinearMap.range Aᵀ.mulVecLin := by
    rw [range_mulVecLin]
    rfl
  rw [gainRank, eq]
  apply rank_drop _ _ hc
  rw [mulVecLin_apply, mulVec_transpose]
  have cast : c ᵥ* A = fun i ↦ ((a ᵥ* W) (F.orderEmbOfFin rfl i) : ℚ) :=
    funext fun i ↦ ((Int.castRingHom ℚ).map_vecMul W a (F.orderEmbOfFin rfl i)).symm
  rwa [cast]

end GroupOptimization.GeneralDeltaIP.Gain
