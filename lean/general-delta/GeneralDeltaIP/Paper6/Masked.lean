import GeneralDeltaChallenges.Paper6Components
import GeneralDeltaIP.DisjointCap.Results
import GeneralDeltaIP.Pivot.Equations

/-! # Restricting to a coordinate class and padding back by zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Slice

open Matrix Polyhedra IP GroupConstrainedIP Binary Cap
open scoped Classical

variable {n r D : ℕ} (L : Submodule ℚ (Vec ℚ n)) (S : Set (Fin n))

def padded := cutSum S (project L S) ⊥

theorem mem_padded {x : Vec ℚ n} : x ∈ padded L S ↔ ∃ y ∈ L, S.indicator y = x := by
  constructor
  · rintro ⟨⟨y,hy,e⟩,f⟩
    change restrictCoords ℚ S y = restrictCoords ℚ S x at e
    change restrictCoords ℚ Sᶜ x = 0 at f
    refine ⟨y,hy,?_⟩
    ext i
    by_cases hi : i ∈ S
    · rw [Set.indicator_of_mem hi]
      exact congrFun e ⟨i,hi⟩
    rw [Set.indicator_of_notMem hi]
    exact (congrFun f ⟨i,hi⟩).symm
  rintro ⟨y,hy,rfl⟩
  refine ⟨⟨y,hy,?_⟩,?_⟩
  · ext i
    exact (Set.indicator_of_mem i.property y).symm
  change restrictCoords ℚ Sᶜ (S.indicator y) = 0
  ext i
  exact Set.indicator_of_notMem i.property y

theorem padded_le (hs : Summand L S) : padded L S ≤ L := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (mem_padded _ _).mp hx
  exact hs y hy

theorem cap_padded : rho (padded L S) = rho (project L S) := by
  rw [padded, disjointCap, rho_bot, mul_one]

theorem cap_subset {T : Set (Fin n)} (ht : S ⊆ T)
    (hc : AtMost (project L T) D) : AtMost (padded L S) D := by
  have e : project L S = project (padded L T) S := by
    ext x
    simp only [mem_project,mem_padded]
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨T.indicator y, ⟨y,hy,rfl⟩,?_⟩
      ext i
      exact Set.indicator_of_mem (ht i.property) y
    rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    refine ⟨y,hy,?_⟩
    ext i
    exact (Set.indicator_of_mem (ht i.property) y).symm
  rw [← rho_le_iff,cap_padded,e]
  apply (rho_project_le _ _).trans
  rw [cap_padded,rho_le_iff]
  exact hc

def masked (A : Mat ℤ n r) : Mat ℤ n r := Matrix.of fun i j ↦ if i ∈ S then A i j else 0

theorem masked_space (A : Mat ℤ n r) :
    Cap.rowSpace (masked S A)ᵀ = padded (Cap.rowSpace Aᵀ) S := by
  have act (x : Vec ℚ r) : overQ (masked S A) *ᵥ x = S.indicator (overQ A *ᵥ x) := by
    ext i
    by_cases h : i ∈ S <;>
      simp [Matrix.mulVec, dotProduct, overQ, masked, Set.indicator, h]
  ext x
  rw [mem_padded,rowSpace_eq_range,rowSpace_eq_range]
  change (∃ y, overQ (masked S A) *ᵥ y = x) ↔ ∃ z, (∃ y, overQ A *ᵥ y = z) ∧ S.indicator z = x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨_,⟨y,rfl⟩,(act y).symm⟩
  rintro ⟨_,⟨y,rfl⟩,rfl⟩
  exact ⟨y,act y⟩

def basis (A : Mat ℤ n r) : Mat ℤ n (overQ Aᵀ).rank :=
  (Aᵀ.submatrix (Greedy.order (overQ Aᵀ) ∅ rfl) id)ᵀ

theorem basis_ok (A : Mat ℤ n r) : Presents (basis A)ᵀ (Cap.rowSpace Aᵀ) := by
  have hi : LinearIndependent ℚ (overQ (basis A)ᵀ).row :=
    (Greedy.order_spec _ _ (show (overQ Aᵀ).rank = (overQ Aᵀ).rank from rfl)).2
  refine ⟨hi,Submodule.eq_of_le_of_finrank_le ?_ ?_⟩
  · apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Greedy.order (overQ Aᵀ) ∅ rfl i,rfl⟩
  change Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ Aᵀ).row)) ≤
    Module.finrank ℚ (Submodule.span ℚ (Set.range (overQ (basis A)ᵀ).row))
  rw [finrank_span_eq_card hi,Fintype.card_fin, ← col_transpose, ← rank_eq_finrank_span_cols,
    rank_transpose]

end GroupOptimization.GeneralDeltaIP.Paper.S6.Slice
