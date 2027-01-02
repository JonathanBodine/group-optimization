import GroupOptimization.DeltaModularIP.Shared.RankError.Distance
import GroupOptimization.DeltaModularIP.Shared.Trace.Cost

/-! # A regular subspace with the same image and trivial kernel

Minimize the dimension while preserving the image. If a kernel word has
a nonzero entry, subtract multiples of that word to pin the entry without
affecting the image. Regularity is preserved by this coordinate operation.
-/

set_option autoImplicit false


/-! # Extending a partial regular graph

A trivial kernel on the left is equivalent to surjective reading on the
right in the dual. Pin in the dual while preserving that image, then
dualize back to obtain a larger regular space with bijective left reading.
-/

set_option autoImplicit false


/-! # Regular graph comparison for the upper bound

Pin a regular comparison down to the rank of its left projection.
The lost dimension is at most the comparison deficit. Extending that
partial graph does not lose any more of the original overlap.
-/

set_option autoImplicit false


/-! # Normalization at a prescribed binary coordinate basis

Surjectivity gives an odd normalized minor at the chosen coordinates.
The rational cap-one chart there is integral and totally unimodular.
Its identity minor certifies full binary rank.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.RankError

open Matrix Module Saturation Cap

theorem regular_chart {ι : Type} [Fintype ι] {r : ℕ} (J : Fin r → ι)
    {R : Submodule (ZMod 2) (ι → ZMod 2)} (hr : Binary.Regular R)
    (hb : Function.Bijective (fun x : R => x.val ∘ J)) :
    ∃ T : Matrix (Fin r) ι ℤ, T.IsTotallyUnimodular ∧
      T.submatrix id J = 1 ∧ Binary.rowSpace T = R := by
  obtain ⟨L, hl, rfl⟩ := hr.exists_lift
  let f := LinearMap.funLeft (ZMod 2) (ZMod 2) J
  have hd : finrank ℚ L = r := by
    have he := (LinearEquiv.ofBijective (f.comp (modTwo L).subtype) hb).finrank_eq
    simpa [finrank_pi] using he
  have hs : (modTwo L).map f = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := hb.2 y
    exact ⟨x.val, x.property, hx⟩
  have ex := exists_presentation L
  rw [hd] at ex
  obtain ⟨A, ha⟩ := ex
  have ho := (odd_normalized_iff_binary_basis ha J).mpr hs
  have hn : magnitude A J ≠ 0 := (normalized_ne_zero_iff A J).mp
    (fun h => ho (h.symm ▸ dvd_zero _))
  obtain ⟨M, hm, he, hrows⟩ := exists_rational_tu_chart ha hl hn
  obtain ⟨T, ht, rfl⟩ := integral_of_rational_tu hm
  have hi : T.submatrix id J = 1 := by
    ext i j
    apply Int.cast_injective (α := ℚ)
    simpa [Matrix.one_apply] using congrArg (fun N => N i j) he
  have hc : ¬ 2 ∣ content T := by
    intro h
    have := h.trans (content_dvd T J)
    simp [magnitude, hi] at this
  refine ⟨T, ht, hi, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact mem_modTwo.mpr ⟨T i, hrows i, rfl⟩
  · rw [Binary.rowSpace, finrank_span_eq_card (binary_independent_of_odd_content hc),
      Fintype.card_fin, finrank_modTwo, hd]

end GroupOptimization.DeltaModularIP.Shared.RankError

/-! # From a regular binary graph to a totally unimodular right block -/

set_option autoImplicit false


/-! # Comparing rank error with the best regular space, in either direction -/

namespace GroupOptimization.DeltaModularIP.Shared.RankError

open Binary Matrix

variable {r s : ℕ} (A : Matrix (Fin r) (Fin s) (ZMod 2))

theorem graph_bijective : Function.Bijective (fun x : graph A ↦ x.val ∘ Sum.inl) := by
  constructor
  · intro x y h
    have he := (mem_graph.mp x.property).trans
      ((congrArg (fun z ↦ z ᵥ* A) h).trans (mem_graph.mp y.property).symm)
    apply Subtype.ext
    funext i
    cases i with
    | inl j => exact congrFun h j
    | inr j => exact congrFun he j
  · intro x
    exact ⟨⟨Sum.elim x (x ᵥ* A),mem_graph.mpr rfl⟩,rfl⟩

end GroupOptimization.DeltaModularIP.Shared.RankError

/-! # Every finite binary space admits an identity chart

Choose a nonsingular minor of a binary row basis and change the row
basis to make that minor the identity. Listing the chosen labels first
and their complement second gives a bijective relabelling.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.RankError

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

end GroupOptimization.DeltaModularIP.Shared.RankError

/-! # Uniform distance bounds and uniform rank error bounds

Every space can be relabelled into an identity chart for its saturated
binary reduction. The relabelling preserves the rational cap as well as
the binary distance. The factor two occurs only in passing from distance
to rank error.
-/

set_option autoImplicit false

