import GroupOptimization.DeltaModularIP.Shared.IntegerProgramming.Gap

/-! # Realizing a capped space by a promised inequality matrix

Use the transpose of a primitive presentation of the perpendicular. The
right-hand side and objective can both be zero. Only the matrix matters
for the rank and minor promises and the kernel.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Matrix Binary Replication

variable {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)} {D : ℕ}

/-- Realize the entire space, up to the choice of numbering of its labels.
The matrix is primitive even when the allowed determinant bound is large. -/
theorem AtMost.exists_kernel (h : AtMost L D) :
    ∃ I : Instance, I.Promised D ∧ content I.Aᵀ = 1 ∧
      ∃ e : Fin I.m ≃ ι, I.kernel = copies L e := by
  let e := (Fintype.equivFin ι).symm
  have hm := (atMost_copies_iff e.surjective).mpr h
  obtain ⟨A,hA,hc,hbound⟩ := (atMost_dual_iff.mpr hm).exists_primitive
  let I : Instance := ⟨_,_,Aᵀ,0,0⟩
  refine ⟨I,⟨hA.rank_transpose,fun J ↦ ?_⟩,?_,e,?_⟩
  · change (Aᵀ.submatrix J id).det.natAbs ≤ D
    rw [← Lattice.magnitude_transpose,transpose_transpose]
    exact hbound J
  · change content Aᵀᵀ = 1
    rwa [transpose_transpose]
  · change Lattice.equations Aᵀ = copies L e
    rw [Lattice.equations_eq_dual,transpose_transpose,hA.2,dual_dual]

/-- Both numerical invariants are unchanged by the realization. -/
theorem AtMost.exists_kernel_invariants (h : AtMost L D) :
    ∃ I : Instance, I.Promised D ∧ content I.Aᵀ = 1 ∧
      rho I.kernel = rho L ∧ d₂ I.kernel = d₂ L := by
  obtain ⟨I,hI,hc,e,he⟩ := h.exists_kernel
  refine ⟨I,hI,hc,?_,?_⟩
  · rw [he,rho_copies e.surjective]
  · rw [he,d₂_copies e.surjective]

end GroupOptimization.DeltaModularIP.Shared.Cap

/-! # The product upper bound

Use a primitive presentation on each side so that the raw maximal
minors satisfy the respective caps. As in the binary block presentation
in Sum.Regular, the rows generate independent choices on the two sides.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap

open Matrix Module
open Binary (directSum joinWords mem_directSum directSum_eq_map_prod)

variable {ι κ : Type} {r s : ℕ}

private theorem block_rows (A : Matrix (Fin r) ι ℤ) (B : Matrix (Fin s) κ ℤ) :
    rowSpace (block A B) = directSum (rowSpace A) (rowSpace B) := by
  let F := Int.castRingHom ℚ
  let l := (joinWords ℚ ι κ).comp (LinearMap.inl _ _ _)
  let q := (joinWords ℚ ι κ).comp (LinearMap.inr _ _ _)
  have hl (i : Fin r) :
      ((block A B).map F).row (finSumFinEquiv (.inl i)) = l ((A.map F).row i) := by
    funext j
    cases j <;> simp [block,F,l,joinWords]
  have hq (i : Fin s) :
      ((block A B).map F).row (finSumFinEquiv (.inr i)) = q ((B.map F).row i) := by
    funext j
    cases j <;> simp [block,F,q,joinWords]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
    cases i with
    | inl j =>
      rw [hl]
      exact mem_directSum.mpr ⟨Submodule.subset_span ⟨j,rfl⟩,(rowSpace B).zero_mem⟩
    | inr j =>
      rw [hq]
      exact mem_directSum.mpr ⟨(rowSpace A).zero_mem,Submodule.subset_span ⟨j,rfl⟩⟩
  have hA : rowSpace A ≤ (rowSpace (block A B)).comap l :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨_,hl i⟩)
  have hB : rowSpace B ≤ (rowSpace (block A B)).comap q :=
    Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact Submodule.subset_span ⟨_,hq i⟩)
  rw [directSum_eq_map_prod]
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  have he : (x,y) = (x,0) + (0,y) := by simp
  rw [he,map_add]
  exact (rowSpace (block A B)).add_mem (hA hx) (hB hy)

variable [Fintype ι] [Fintype κ]

theorem upper (U : Submodule ℚ (ι → ℚ)) (V : Submodule ℚ (κ → ℚ)) :
    rho (directSum U V) ≤ rho U * rho V := by
  obtain ⟨A,hA,_,ha⟩ := (rho_le_iff.mp (le_refl (rho U))).exists_primitive
  obtain ⟨B,hB,_,hb⟩ := (rho_le_iff.mp (le_refl (rho V))).exists_primitive
  have rows : rowSpace (block A B) = directSum U V := by
    rw [block_rows, hA.2, hB.2]
  apply rho_le_iff.mpr
  refine ⟨_,block A B,⟨?_,rows⟩,fun f ↦ (Nat.div_le_self _ _).trans (block_bound ha hb f)⟩
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  change _ = finrank ℚ (rowSpace (block A B))
  rw [rows,Binary.finrank_directSum]

end GroupOptimization.DeltaModularIP.Shared.Cap.DisjointCap

/-! # Multiplicativity of the cap on disjoint coordinate sets

On a disjoint sum, the projection and complementary section recover
the two factors. Thus cap descent gives the reverse inequality to the
block determinant estimate.
-/

namespace GroupOptimization.DeltaModularIP.Shared.Cap

open Binary

theorem disjointCap :
    ∀ {ι : Type} [Fintype ι] (S : Set ι) [Fintype S] [Fintype ↥(Sᶜ : Set ι)]
      (U : Submodule ℚ (S → ℚ)) (V : Submodule ℚ (↥(Sᶜ : Set ι) → ℚ)),
      rho (Binary.cutSum S U V) = rho U * rho V := by
  intro ι _ S _ _ U V
  classical
  apply le_antisymm
  · rw [← Replication.rho_copies (Equiv.Set.sumCompl S).surjective, copies_cutSum]
    exact DisjointCap.upper U V
  have left : sectionSpace (cutSum S U V) S = U := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,_,rfl⟩ := mem_sectionSpace.mp hx
      exact (mem_cutSum.mp hy).1
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension S x
    refine mem_sectionSpace.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,hz,he⟩
    · rwa [he]
    rw [hz]
    exact V.zero_mem
  have right : project (cutSum S U V) Sᶜ = V := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
      exact (mem_cutSum.mp hy).2
    intro hx
    obtain ⟨y,hz,he⟩ := exists_zero_extension Sᶜ x
    rw [compl_compl] at hz
    refine mem_project.mpr ⟨y,mem_cutSum.mpr ⟨?_,?_⟩,he⟩
    · rw [hz]
      exact U.zero_mem
    rwa [he]
  simpa only [left,right,mul_comm] using rho_project_mul_section_le (cutSum S U V) S

end GroupOptimization.DeltaModularIP.Shared.Cap
