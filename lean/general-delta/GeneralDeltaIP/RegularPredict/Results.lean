import GeneralDeltaChallenges.RegularPredict

/-! # Predicting a low-rank rectangle from samples on both sides -/

namespace GroupOptimization.GeneralDeltaIP.RecoverRegular

open Matrix Module Submodule Function
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {m : ℕ}

theorem spanningRows (M : Matrix I J (ZMod 2)) :
    ∃ B : Set I, B.ncard = M.rank ∧
      span (ZMod 2) (M.row '' B) = span (ZMod 2) (Set.range M.row) := by
  obtain ⟨B,_,_,spans,rows⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) M.row) (Set.empty_subset Set.univ)
  rw [Set.image_univ] at spans
  have same : span (ZMod 2) (M.row '' B) = span (ZMod 2) (Set.range M.row) :=
    le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr spans)
  have hr : LinearIndependent (ZMod 2) (M.row ∘ (Subtype.val : B → I)) := rows
  refine ⟨B,?_,same⟩
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card,← finrank_span_eq_card hr,
    Set.range_comp,Subtype.range_coe,same,← M.rank_eq_finrank_span_row]

/-- Repeat an arbitrary index to fill any unused sample positions. -/
theorem rowFactor (M : Matrix I J (ZMod 2)) (h : M.rank ≤ m) (base : I) :
    ∃ (a : Fin m → I) (D : Matrix I (Fin m) (ZMod 2)), D * M.submatrix a id = M := by
  obtain ⟨S,card,same⟩ := spanningRows M
  have bound : Fintype.card S ≤ Fintype.card (Fin m) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,card]
    exact h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le bound
  let a := Function.extend e (Subtype.val : S → I) (fun _ ↦ base)
  have sub : M.row '' S ⊆ Set.range (M.row ∘ a) := by
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨e ⟨i,hi⟩,congrArg M.row (e.injective.extend_apply _ _ ⟨i,hi⟩)⟩
  have mem (i : I) : M.row i ∈ span (ZMod 2) (Set.range (M.row ∘ a)) := by
    apply span_mono sub
    rw [same]
    exact Submodule.subset_span ⟨i,rfl⟩
  simp only [Submodule.mem_span_range_iff_exists_fun] at mem
  choose d eq using mem
  refine ⟨a,Matrix.of d,?_⟩
  ext i j
  simpa [Matrix.mul_apply,Finset.sum_apply] using congrFun (eq i) j

private theorem generalized (M : Matrix I J (ZMod 2)) :
    ∃ N : Matrix J I (ZMod 2), M * N * M = M := by
  let f := M.mulVecLin
  obtain ⟨p,hp⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨q,hq⟩ := p.exists_extend
  let N := LinearMap.toMatrix' q
  have act (x : J → ZMod 2) : (M * N * M) *ᵥ x = M *ᵥ x := by
    dsimp only [N]
    rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,LinearMap.toMatrix'_mulVec]
    change f (q (f x)) = f x
    have eq : q (f x) = p (f.rangeRestrict x) := DFunLike.congr_fun hq (f.rangeRestrict x)
    rw [eq]
    exact congrArg Subtype.val (DFunLike.congr_fun hp (f.rangeRestrict x))
  refine ⟨N,?_⟩
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (act (Pi.single j 1)) i

theorem predict_ok : Predict := by
  intro n m B S T hs ht rank
  let M := rect B S T
  obtain ⟨s,hs⟩ := hs
  obtain ⟨t,ht⟩ := ht
  obtain ⟨a,E,rows⟩ := rowFactor M rank ⟨s,hs⟩
  obtain ⟨c,D,cols⟩ := rowFactor Mᵀ ((rank_transpose M).trans_le rank) ⟨t,ht⟩
  have cols' : M.submatrix id c * Dᵀ = M := by
    have e := congrArg Matrix.transpose cols
    rw [transpose_mul,transpose_transpose] at e
    exact e
  obtain ⟨N,inv⟩ := generalized M
  let F := Dᵀ * N * E
  have representation : (M.submatrix id c * F) * M.submatrix a id = M := by
    unfold F
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,cols',Matrix.mul_assoc (M * N),rows,inv]
  refine ⟨Subtype.val ∘ a,Subtype.val ∘ c,F,fun i ↦ (a i).property,fun i ↦ (c i).property,?_⟩
  intro i hi j hj
  exact congrArg (fun A ↦ A ⟨i,hi⟩ ⟨j,hj⟩) representation.symm

end GroupOptimization.GeneralDeltaIP.RecoverRegular
