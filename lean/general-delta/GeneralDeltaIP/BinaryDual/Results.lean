import GeneralDeltaChallenges.BinaryDual
import GeneralDeltaIP.BinaryFixed.Results
import GeneralDeltaIP.Binary.Duality

/-! # Recovering the kernel and a coordinate basis from the reduced table -/

namespace GroupOptimization.GeneralDeltaIP.BinaryCode

open Matrix Finset Module

variable {r n : ℕ}

theorem mem_dual_space (A : Matrix (Fin r) (Fin n) (ZMod 2)) (y : Fin n → ZMod 2) :
    y ∈ Binary.dual (space A) ↔ A *ᵥ y = 0 := by
  rw [Binary.mem_dual]
  constructor
  · exact fun h ↦ funext fun i ↦ h _ (Submodule.subset_span ⟨i,rfl⟩)
  intro h x hx
  obtain ⟨c,rfl⟩ := (mem_space_iff A x).mp hx
  rw [← dotProduct_mulVec,h,dotProduct_zero]

theorem rank_space (A : Matrix (Fin r) (Fin n) (ZMod 2)) :
    finrank (ZMod 2) (space A) = A.rank := by
  rw [← rank_transpose A,rank_eq_finrank_span_cols,col_transpose]
  rfl

theorem dual_of (s : Sweep) : Dual := by
  intro r n A
  obtain ⟨red,eq⟩ := s A
  have h : Binary.dual (space (checks A)) = space A := by
    ext y
    rw [mem_dual_space,checks,mulVec_transpose,vecMul_sub,vecMul_one,← eq,fixed _ red,residual]
  rw [← h,Binary.dual_dual]

theorem basisResult_of (s : Sweep) : BasisResult := by
  intro r n A
  obtain ⟨red,eq⟩ := s A
  have span : space (basis A) = space A := by
    rw [← eq]
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact Submodule.subset_span ⟨order A i,rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    by_cases hi : i ∈ keys A
    · have ran : Set.range (order A) = (keys A : Set (Fin n)) :=
        (keys A).range_orderEmbOfFin rfl
      obtain ⟨j,rfl⟩ := ran.ge hi
      exact Submodule.subset_span ⟨j,rfl⟩
    have zero : table A i = 0 := by simpa [keys,pivots] using hi
    exact (show (table A).row i = 0 from zero).symm ▸ Submodule.zero_mem _
  have card : (keys A).card = A.rank := by
    rw [keys,← dimension _ red,eq,rank_space]
  refine ⟨span,?_,?_,card⟩
  · ext i j
    have mem : order A j ∈ pivots (table A) := (keys A).orderEmbOfFin_mem rfl j
    have inj : Function.Injective (order A) := ((keys A).orderEmbOfFin rfl).injective
    change table A (order A i) (order A j) = _
    simp [red _ mem,inj.eq_iff,Matrix.one_apply]
  rw [linearIndependent_iff_card_eq_finrank_span,Set.finrank,Fintype.card_fin]
  change (keys A).card = finrank (ZMod 2) (space (basis A))
  rw [span,rank_space,card]

end GroupOptimization.GeneralDeltaIP.BinaryCode
