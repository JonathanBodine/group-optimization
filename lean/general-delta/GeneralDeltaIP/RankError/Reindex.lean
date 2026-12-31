import GeneralDeltaChallenges.ChartBound
import GeneralDeltaIP.RankError.Basic
import GeneralDeltaIP.Replication.Read

/-! # Every finite binary space admits an identity chart

Choose a nonsingular minor of a binary row basis and change the row
basis to make that minor the identity. Listing the chosen labels first
and their complement second gives a bijective relabelling.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.RankError

open Matrix Module Replication GroupConstrainedIP.MinorBounds

variable {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2))

private theorem chart_rows {r : ℕ} (M : Matrix (Fin r) ι (ZMod 2))
    (hi : LinearIndependent (ZMod 2) Mᵀ.col) (hu : ∀ i, M.row i ∈ U) :
    ∃ (J : Fin r → ι) (T : Matrix (Fin r) ι (ZMod 2)),
      Function.Injective J ∧ T.submatrix id J = 1 ∧ ∀ i, T.row i ∈ U := by
  obtain ⟨J, hJ⟩ := (independent_iff_square Mᵀ).mp hi
  rw [← transpose_submatrix, det_transpose] at hJ
  have hj : Function.Injective J := by
    intro i j he
    by_contra hne
    exact hJ (det_zero_of_column_eq hne (by simp [he]))
  let P := M.submatrix id J
  let T := P⁻¹ * M
  have ht : T.submatrix id J = 1 := by
    rw [show T = P⁻¹ * M from rfl, submatrix_mul _ _ _ id _ Function.bijective_id,
      submatrix_id_id]
    exact nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hJ)
  have hm (i : Fin r) : T.row i ∈ U := by
    change (P⁻¹ i) ᵥ* M ∈ U
    rw [vecMul_eq_sum]
    exact U.sum_mem fun j _ => U.smul_mem _ (hu j)
  exact ⟨J, T, hj, ht, hm⟩

private theorem to_graph {r : ℕ} (hd : finrank (ZMod 2) U = r)
    (J : Fin r → ι) (T : Matrix (Fin r) ι (ZMod 2)) (hj : Function.Injective J)
    (ht : T.submatrix id J = 1) (hm : ∀ i, T.row i ∈ U) :
    ∃ (s : ℕ) (e : Fin r ⊕ Fin s ≃ ι) (A : Matrix (Fin r) (Fin s) (ZMod 2)),
      copies U e = graph A := by
  classical
  let C := {i // i ∉ Set.range J}
  let s := Fintype.card C
  let e : Fin r ⊕ Fin s ≃ ι :=
    ((Equiv.ofInjective J hj).sumCongr (Fintype.equivFin C).symm).trans
      (Equiv.sumCompl (fun i => i ∈ Set.range J))
  let A := T.submatrix id (e ∘ Sum.inr)
  have he : fromCols (1 : Matrix (Fin r) (Fin r) (ZMod 2)) A = T.submatrix id e := by
    ext i (j | j)
    · exact congrArg (fun N => N i j) ht.symm
    · rfl
  refine ⟨s, e, A, Eq.symm (Submodule.eq_of_le_of_finrank_eq ?_ ?_)⟩
  · rw [graph, he]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨T.row i, hm i, rfl⟩
  · rw [finrank_graph]
    exact hd.symm.trans
      (Submodule.equivMapOfInjective _ (read_injective e.surjective) U).finrank_eq

theorem reindex :
    ∃ (r s : ℕ) (e : Fin r ⊕ Fin s ≃ ι) (A : Matrix (Fin r) (Fin s) (ZMod 2)),
      copies U e = graph A := by
  let b := finBasis (ZMod 2) U
  have hi := b.linearIndependent.map' U.subtype (LinearMap.ker_eq_bot.mpr U.subtype_injective)
  obtain ⟨J, T, hj, ht, hm⟩ := chart_rows U (Matrix.of (U.subtype ∘ b)) hi
    (fun i => (b i).property)
  exact ⟨_, to_graph U rfl J T hj ht hm⟩

end GroupOptimization.GeneralDeltaIP.RankError
