import GeneralDeltaChallenges.AstraWalksAlternating
import GeneralDeltaIP.Binary.Metric

/-! # Codimension loss via the rank-nullity formula -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K I J G : Type} [Field K]

theorem characters : Characters := by
  intro G _ _
  exact ⟨AddChar.card_eq,fun x h ↦ by simp [AddChar.sum_apply_eq_ite,h]⟩

open LinearMap Module

theorem loss [Fintype I] [Fintype J] {E : Type} [Fintype E] (A : Matrix E I K)
    (M : Matrix I J K) (s : ℕ) (h : Fintype.card I ≤ A.rank+s) :
    M.rank ≤ s+(A*M).rank := by
  have d := Binary.finrank_map_add_finrank_inf_ker (range M.mulVecLin) A.mulVecLin
  have l := A.mulVecLin.finrank_range_add_finrank_ker
  have u := Submodule.finrank_mono (show range M.mulVecLin ⊓ ker A.mulVecLin ≤
    ker A.mulVecLin from inf_le_right)
  rw [finrank_pi] at l
  change Fintype.card I ≤ finrank K (range A.mulVecLin)+s at h
  change finrank K (range M.mulVecLin) ≤ s + finrank K (range (toLin' (A*M)))
  rw [toLin'_mul,range_comp]
  change finrank K (range M.mulVecLin) ≤ s +
    finrank K ((range M.mulVecLin).map A.mulVecLin)
  omega

theorem rankRestriction : RankRestriction := by
  intro K I J E H _ _ _ _ _ M A B s t a b
  have l := loss Aᵀ M s (by rwa [rank_transpose])
  have r := loss Bᵀ (Aᵀ*M)ᵀ t (by rwa [rank_transpose])
  rw [← transpose_mul,rank_transpose,rank_transpose] at r
  have d := l.trans (Nat.add_le_add_left r s)
  rw [← add_assoc] at d
  refine ⟨d,?_⟩
  intro zero
  have z : Aᵀ*M*B = 0 := by
    rw [Matrix.mul_assoc]
    ext i j
    exact zero (A.col i) ⟨Pi.single i 1,by simp⟩ (B.col j) ⟨Pi.single j 1,by simp⟩
  simpa [z] using d

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
