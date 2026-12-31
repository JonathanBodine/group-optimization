import GeneralDeltaChallenges.RankLift
import GeneralDeltaIP.SignedCopies.Stack
import GeneralDeltaIP.Binary.Metric

/-!
# Gain rank under signs and restriction

The gain rank is the distance between the row space of the top block
and the row space of the stack. Changing signs preserves both dimensions,
and restricting to fewer columns projects both spaces by the same map.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Matrix Module Cap SignedCopies

variable {N h r : ℕ}

/-- Moving the column factors onto the input vector commutes with real extension. -/
theorem real_orient_mul (T : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ) (x : Fin N → ℝ) :
    realMatrix (orient T s) *ᵥ x = realMatrix T *ᵥ (fun i ↦ (s i : ℝ) * x i) := by
  ext i
  simp [realMatrix, orient, Matrix.mulVec, dotProduct, mul_assoc]

private def signMap (s : Fin N → ℤ) (F : Finset (Fin N)) :
    (Fin F.card → ℚ) →ₗ[ℚ] (Fin F.card → ℚ) where
  toFun x j := x j * (s (F.orderEmbOfFin rfl j) : ℚ)
  map_add' x y := by funext j; simp [add_mul]
  map_smul' t x := by funext j; simp [mul_assoc]

private theorem sign_injective {s : Fin N → ℤ} (hs : ∀ i, |s i| = 1) (F : Finset (Fin N)) :
    Function.Injective (signMap s F) := by
  intro x y he
  funext i
  have nz : s (F.orderEmbOfFin rfl i) ≠ 0 := abs_ne_zero.mp ((hs _).trans_ne one_ne_zero)
  exact mul_right_cancel₀ (show (s (F.orderEmbOfFin rfl i) : ℚ) ≠ 0 by exact_mod_cast nz)
    (congrFun he i)

private theorem signed_space (A : Matrix (Fin h) (Fin N) ℤ) (s : Fin N → ℤ)
    (F : Finset (Fin N)) :
    rowSpace (restrictCols F (orient A s)) = (rowSpace (restrictCols F A)).map (signMap s F) := by
  rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
  funext i j
  exact Int.cast_mul _ _

/-- A common sign change on columns preserves gain rank on every support. -/
theorem gainRank_orient (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    {s : Fin N → ℤ} (hs : ∀ i, |s i| = 1) (F : Finset (Fin N)) :
    gainRank (orient T s) (orient W s) F = gainRank T W F := by
  have dim (U : Submodule ℚ (Fin F.card → ℚ)) :
      finrank ℚ (U.map (signMap s F)) = finrank ℚ U :=
    (Submodule.equivMapOfInjective _ (sign_injective hs F) U).finrank_eq.symm
  rw [gainRank, signed_space, signed_space, ← Submodule.map_sup, dim, dim, gainRank]

private theorem restrict_space {F S : Finset (Fin N)} (f : Fin F.card → Fin S.card)
    (hf : ∀ i, S.orderEmbOfFin rfl (f i) = F.orderEmbOfFin rfl i)
    (A : Matrix (Fin h) (Fin N) ℤ) :
    rowSpace (restrictCols F A) =
      (rowSpace (restrictCols S A)).map (LinearMap.funLeft ℚ ℚ f) := by
  rw [rowSpace, rowSpace, Submodule.map_span, ← Set.range_comp]
  refine congrArg (Submodule.span ℚ) (congrArg Set.range ?_)
  funext i j
  change (A i (F.orderEmbOfFin rfl j) : ℚ) = (A i (S.orderEmbOfFin rfl (f j)) : ℚ)
  rw [hf]

/-- Projecting both row spaces onto fewer columns cannot increase gain rank. -/
theorem gainRank_mono (T : Matrix (Fin h) (Fin N) ℤ) (W : Matrix (Fin r) (Fin N) ℤ)
    {F S : Finset (Fin N)} (le : F ⊆ S) : gainRank T W F ≤ gainRank T W S := by
  have lift (i : Fin F.card) : ∃ j, S.orderEmbOfFin rfl j = F.orderEmbOfFin rfl i := by
    change F.orderEmbOfFin rfl i ∈ Set.range (S.orderEmbOfFin rfl)
    rw [Finset.range_orderEmbOfFin]
    exact le (F.orderEmbOfFin_mem rfl i)
  choose f hf using lift
  let U := rowSpace (restrictCols S T)
  let V := rowSpace (restrictCols S W)
  let g := LinearMap.funLeft ℚ ℚ f
  have hmap := Binary.distance_map_le U (U ⊔ V) g
  rw [Binary.distance_of_le (Submodule.map_mono le_sup_left),
    Binary.distance_of_le le_sup_left] at hmap
  rw [gainRank, restrict_space f hf, restrict_space f hf, ← Submodule.map_sup, gainRank]
  exact hmap

end GroupOptimization.GeneralDeltaIP.Gain
