import GeneralDeltaChallenges.RankError
import GeneralDeltaIP.RankError.Chart

/-! # From a regular binary graph to a totally unimodular right block -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix

theorem of_regular_graph {r s : ℕ} {R : Submodule (ZMod 2) (Fin r ⊕ Fin s → ZMod 2)}
    (hr : Binary.Regular R) (hb : Function.Bijective (fun x : R => x.val ∘ Sum.inl)) :
    ∃ T : Matrix (Fin r) (Fin s) ℤ, T.IsTotallyUnimodular ∧
      graph (T.map (Int.castRingHom (ZMod 2))) = R := by
  obtain ⟨M, hm, hi, hrm⟩ := regular_chart Sum.inl hr hb
  let T := M.submatrix id Sum.inr
  have he : fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2))
      (T.map (Int.castRingHom (ZMod 2))) = M.map (Int.castRingHom (ZMod 2)) := by
    ext i (j | j)
    · have h : M i (.inl j) = if i = j then 1 else 0 := by
        simpa [Matrix.one_apply] using congrArg (fun N => N i j) hi
      simp [h, Matrix.one_apply]
    · rfl
  refine ⟨T, hm.submatrix id Sum.inr, ?_⟩
  rw [graph, he]
  exact hrm

end GroupOptimization.GeneralDeltaIP.RankError
