import TrimodularIP.Sites.Matrix
import TrimodularIP.Representatives.Independent

/-! # Optimal vertices in standard form for Lemma 8.3 -/

noncomputable section
namespace GroupOptimization.TrimodularIP.Deletion

open Matrix Function Representatives

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Write a feasible point as u − v with v in the kernel of A. Duality gives
nonnegative prices agreeing with f on this kernel. Reduce the support of
the optimum while preserving the row evaluations of A. Complementary
slackness ensures the reduced point is still optimal. -/
theorem standard_optimum (A : Matrix κ ι ℝ) (b : κ → ℝ) (f : (ι → ℝ) →ₗ[ℝ] ℝ)
    (h : ∃ x, 0 ≤ x ∧ A *ᵥ x = b)
    (hlb : ∃ t : ℝ, ∀ x, 0 ≤ x → A *ᵥ x = b → t ≤ f x) :
    ∃ z, 0 ≤ z ∧ A *ᵥ z = b ∧ (∀ x, 0 ≤ x → A *ᵥ x = b → f z ≤ f x) ∧
      ∀ d, A *ᵥ d = 0 → support d ⊆ support z → d = 0 := by
  classical
  obtain ⟨u, hu, he⟩ := h
  obtain ⟨t, ht⟩ := hlb
  let V := LinearMap.ker A.mulVecLin
  have bounded (v : V) (hv : V.subtype v ≤ u) : (f.comp V.subtype) v ≤ f u - t := by
    have hk : A *ᵥ v.val = 0 := v.property
    have hl := ht (u - v.val) (sub_nonneg.mpr hv) (by rw [mulVec_sub, he, hk, sub_zero])
    rw [map_sub] at hl
    exact le_sub_comm.mp hl
  obtain ⟨v, y, hv, hy, hf, _, hcs⟩ := finiteLPDuality V.subtype u (f.comp V.subtype)
    ⟨0, by simpa using hu⟩ ⟨f u - t, bounded⟩
  let r := u - v.val
  have hr : 0 ≤ r := sub_nonneg.mpr hv
  have har : A *ᵥ r = b := by
    have hk : A *ᵥ v.val = 0 := v.property
    rw [show r = u - v.val from rfl, mulVec_sub, he, hk, sub_zero]
  obtain ⟨z, hz, hagree, _, hi⟩ := reduceSupport (LinearMap.range Aᵀ.mulVecLin) r 0 le_rfl
  have hz0 : 0 ≤ z := by
    intro i
    rcases (show 0 ≤ r i from hr i).eq_or_lt with hi | hi
    · exact ((hz i).1 hi.symm).symm.le
    exact nonneg_of_mul_nonneg_left (hz i).2 hi
  have haz : A *ᵥ z = b := by
    rw [← har]
    funext i
    change A i ⬝ᵥ z = A i ⬝ᵥ r
    rw [dotProduct_comm, dotProduct_comm (A i) r]
    exact hagree (A i) ⟨Pi.single i 1, mulVec_single_one Aᵀ i⟩
  refine ⟨z, hz0, haz, ?_, ?_⟩
  · intro x hx hax
    have hz' : y ⬝ᵥ z = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hc : y i * r i = 0 := hcs i
      exact mul_eq_zero.mpr ((mul_eq_zero.mp hc).imp_right (hz i).1)
    have hk : A *ᵥ (x - z) = 0 := by rw [mulVec_sub, hax, haz, sub_self]
    have hd : y ⬝ᵥ (x - z) = f (x - z) := hf ⟨x - z, hk⟩
    rw [dotProduct_sub, hz', sub_zero, map_sub] at hd
    rw [← sub_nonneg, ← hd]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)
  · intro d hd hs
    refine hi d hs ?_
    rintro _ ⟨w, rfl⟩
    rw [mulVecLin_apply, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      hd, zero_dotProduct]

end GroupOptimization.TrimodularIP.Deletion
