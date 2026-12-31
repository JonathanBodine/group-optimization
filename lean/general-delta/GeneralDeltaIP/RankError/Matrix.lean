import GeneralDeltaIP.RankError.Basic

/-! # The graph of a TU matrix and the minimum rank error -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix Binary

variable {r s : ℕ} {T : Matrix (Fin r) (Fin s) ℤ}

/-- Adjoining the identity gives a TU representative of the graph. -/
theorem regular_graph (hT : T.IsTotallyUnimodular) :
    Regular (graph (T.map (Int.castRingHom (ZMod 2)))) := by
  refine ⟨r,fromCols (1 : Matrix (Fin r) (Fin r) ℤ) T,hT.one_fromCols T,?_⟩
  have he : (fromCols (1 : Matrix (Fin r) (Fin r) ℤ) T).map (Int.castRingHom (ZMod 2)) =
      fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) (T.map (Int.castRingHom (ZMod 2))) := by
    ext i j
    cases j <;> simp [Matrix.one_apply]
  rw [rowSpace,he,graph]

theorem zero_tu : (0 : Matrix (Fin r) (Fin s) ℤ).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff]
  intro k f g
  cases k with
  | zero => exact ⟨1,by simp [det_fin_zero]⟩
  | succ k => exact ⟨0,by simp⟩

variable (A : Matrix (Fin r) (Fin s) (ZMod 2))

theorem exists_min_error :
    ∃ T : Matrix (Fin r) (Fin s) ℤ, T.IsTotallyUnimodular ∧ error A T = mu A := by
  have h : {k : ℕ | ∃ T : Matrix (Fin r) (Fin s) ℤ,
      T.IsTotallyUnimodular ∧ error A T = k}.Nonempty := ⟨_,0,zero_tu,rfl⟩
  exact Nat.sInf_mem h

theorem mu_le_error (hT : T.IsTotallyUnimodular) : mu A ≤ error A T :=
  Nat.sInf_le (s := {k : ℕ | ∃ T : Matrix (Fin r) (Fin s) ℤ,
    T.IsTotallyUnimodular ∧ error A T = k}) ⟨T,hT,rfl⟩

end GroupOptimization.GeneralDeltaIP.RankError
