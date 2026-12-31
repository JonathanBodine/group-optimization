import GeneralDeltaChallenges.Ports
import GeneralDeltaIP.FullRestriction.Basic

/-!
# Signed column types at a matrix node

Read a signed column on a row basis. Each reading is ternary by total
unimodularity. The basis has at most five rows and determines the
entire column, including the zero column.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts

open Finset Matrix

theorem column_types {a r c : ℕ} {A : Matrix (Fin r) (Fin a) ℤ}
    (tu : A.IsTotallyUnimodular) (rank : (overQ A).rank ≤ 5)
    (j : Fin c → Fin a) (s : Fin c → ℤ) (hs : ∀ t, |s t| ≤ 1) :
    ∃ τ : Fin c → Fin 243, ∀ t u, τ t = τ u →
      A *ᵥ Pi.single (j t) (s t) = A *ᵥ Pi.single (j u) (s u) := by
  obtain ⟨k, f, basis⟩ := Cap.exists_presentation_submatrix A
  let U := A.submatrix f id
  have hU : U.IsTotallyUnimodular := tu.submatrix f id
  obtain ⟨C, eq⟩ := Gain.FullRestriction.integral_factor hU basis
  have hk : k ≤ 5 := by
    rw [← basis.dim, Cap.rowSpace, ← rank_eq_finrank_span_row]
    exact rank
  let w (t) := U *ᵥ Pi.single (j t) (s t)
  have bound (t i) : |w t i| ≤ 1 := by
    have entry : |U i (j t)| ≤ 1 := by
      obtain ⟨z, hz⟩ := hU.apply i (j t)
      rw [← hz]
      cases z <;> decide
    unfold w
    rw [mulVec_single]
    change |U i (j t) * s t| ≤ 1
    rw [abs_mul]
    exact (mul_le_mul entry (hs t) (abs_nonneg _) zero_le_one).trans (by decide)
  let code (t : Fin c) (i : Fin k) : Fin 3 :=
    ⟨(w t i + 1).toNat, by have := abs_le.mp (bound t i); omega⟩
  have le : Fintype.card (Fin k → Fin 3) ≤ 243 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) hk
  let e := Fintype.equivFin (Fin k → Fin 3)
  refine ⟨fun t ↦ Fin.castLE le (e (code t)), ?_⟩
  intro t u he
  have same : code t = code u := e.injective (Fin.ext (congrArg (@Fin.val 243) he))
  have equal : w t = w u := by
    funext i
    have ht := abs_le.mp (bound t i)
    have hu := abs_le.mp (bound u i)
    have diff : (w t i + 1).toNat = (w u i + 1).toNat := congrArg Fin.val (congrFun same i)
    omega
  rw [eq, ← mulVec_mulVec, ← mulVec_mulVec]
  exact congrArg (C *ᵥ ·) equal

end GroupOptimization.GeneralDeltaIP.Packing.MatrixPorts
