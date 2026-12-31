import GeneralDeltaChallenges.PortFundamental
import GeneralDeltaIP.Binary.Projection

/-! # Fundamental circuits and extension of a circuit minus one label -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Module Function Binary PortSign
open scoped Classical

variable {E : Type} [Fintype E] {p : ℕ}

/-- Independence on a set excludes precisely the nonzero dependencies
supported on that set. -/
private theorem independent_iff (A : Matrix (Fin p) E ℚ) (S : Set E) :
    LinearIndepOn ℚ A.col S ↔ ∀ x ∈ dependencies A, support x ⊆ S → x = 0 := by
  let B := A.submatrix id (Subtype.val : S → E)
  have restricted (x : E → ℚ) (off : restrictCoords ℚ Sᶜ x = 0) :
      A *ᵥ x = B *ᵥ restrictCoords ℚ S x :=
    funext fun i ↦ dotProduct_restrictCoords S (A i) x off
  change LinearIndependent ℚ B.col ↔ _
  rw [← mulVec_injective_iff,← coe_mulVecLin,← LinearMap.ker_eq_bot,
    ker_mulVecLin_eq_bot_iff]
  constructor
  · intro h x hx sub
    have off : restrictCoords ℚ Sᶜ x = 0 := by
      funext k
      exact not_not.mp fun hk ↦ k.property (sub hk)
    have inside := h _ ((restricted x off).symm.trans hx)
    funext k
    by_cases hk : k ∈ S
    · exact congrFun inside ⟨k,hk⟩
    exact congrFun off ⟨k,hk⟩
  intro h v hv
  obtain ⟨x,off,rfl⟩ := exists_zero_extension S v
  have zero : x = 0 := by
    refine h x ((restricted x off).trans hv) fun k hk ↦ ?_
    by_contra miss
    exact hk (congrFun off ⟨k,miss⟩)
  rw [zero,map_zero]

omit [Fintype E] in
private theorem basis_iff (A : Matrix (Fin p) E ℚ) (I : Fin p → E) :
    basisAt A I ↔ LinearIndependent ℚ (A.col ∘ I) := by
  rw [basisAt,← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_col_iff_isUnit]
  rfl

theorem fundamental : Fundamental := by
  intro E _ p A I h j hj
  have li := (basis_iff A I).mp h
  have indep := (linearIndepOn_range_iff li.injective.of_comp A.col).mpr li
  have span : Submodule.span ℚ (A.col '' Set.range I) = ⊤ := by
    rw [← Set.range_comp]
    exact li.span_eq_top_of_card_eq_finrank' (by simp)
  have dep : ¬ LinearIndepOn ℚ A.col (insert j (Set.range I)) := by
    intro hi
    exact hj ((linearIndepOn_insert_iff.mp hi).2 (by rw [span]; trivial))
  rw [independent_iff] at dep
  push Not at dep
  obtain ⟨y,hy,sub,ne⟩ := dep
  have unique (w) (hw : w ∈ dependencies A) (sw : support w ⊆ insert j (Set.range I))
      (zero : w j = 0) : w = 0 := by
    refine (independent_iff A _).mp indep w hw fun k hk ↦ ?_
    rcases sw hk with rfl | h
    · exact (hk zero).elim
    exact h
  have nz : y j ≠ 0 := fun e ↦ ne (unique _ hy sub e)
  let x := (y j)⁻¹ • y
  have mem : x ∈ dependencies A := (dependencies A).smul_mem _ hy
  have one : x j = 1 := inv_mul_cancel₀ nz
  have sx : support x ⊆ insert j (Set.range I) := by
    intro k hk
    exact sub (show y k ≠ 0 from fun e ↦ hk (by simp [x,e]))
  refine ⟨x,⟨mem,fun h ↦ one_ne_zero (one.symm.trans (congrFun h j)),?_⟩,one,hj,sx⟩
  intro w hw sw
  refine ⟨w j,sub_eq_zero.mp (unique _ ((dependencies A).sub_mem hw
    ((dependencies A).smul_mem _ mem)) ?_ (by simp [one]))⟩
  intro k hk
  apply sx
  by_contra miss
  have e : x k = 0 := not_not.mp miss
  have f : w k = 0 := not_not.mp fun h ↦ miss (sw h)
  exact hk (by simp [e,f])

theorem extend : Extend := by
  intro E _ p A full x hx j hj
  let S := support x \ {j}
  have indep : LinearIndepOn ℚ A.col S := by
    refine (independent_iff A S).mpr fun w hw sub ↦ ?_
    obtain ⟨c,rfl⟩ := hx.2.2 w hw fun _ h ↦ (sub h).1
    have zero : (c • x) j = 0 := not_not.mp fun h ↦ (sub h).2 rfl
    simp [hj] at zero
    rw [zero,zero_smul]
  obtain ⟨B,_,contains,spans,ind⟩ := exists_linearIndepOn_extension indep (Set.subset_univ S)
  have cover : Submodule.span ℚ (A.col '' B) = Submodule.span ℚ (Set.range A.col) := by
    rw [Set.image_univ] at spans
    exact le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
      (Submodule.span_le.mpr spans)
  have card : Fintype.card B = p := by
    have li : LinearIndependent ℚ (A.col ∘ (Subtype.val : B → E)) := ind
    rw [← finrank_span_eq_card li,Set.range_comp,Subtype.range_val,cover,
      ← rank_eq_finrank_span_cols,full.rank_matrix,Fintype.card_fin]
  let e := (Fintype.equivFinOfCardEq card).symm
  let I := fun i ↦ (e i).val
  have outside : j ∉ B := by
    intro inside
    apply hx.2.1
    refine (independent_iff A B).mp ind x hx.1 fun k hk ↦ ?_
    by_cases h : k = j
    · exact h.symm ▸ inside
    exact contains ⟨hk,h⟩
  refine ⟨I,(basis_iff A I).mpr (ind.comp e e.injective),hj,?_,?_⟩
  · rintro ⟨i,rfl⟩
    exact outside (e i).property
  intro k hk
  by_cases h : k = j
  · exact .inl h
  obtain ⟨i,hi⟩ := e.surjective ⟨k,contains ⟨hk,h⟩⟩
  exact .inr ⟨i,congrArg Subtype.val hi⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
