import GeneralDeltaChallenges.GainHull
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Support tests for a finite convex hull -/

namespace GroupOptimization.GeneralDeltaIP.Gain.Hull

variable {r : ℕ} {S : Set (Fin r → ℝ)}

theorem support (fin : S.Finite) (x : Fin r → ℝ)
    (best : ∀ c : Fin r → ℝ, ∃ u ∈ S, c ⬝ᵥ x ≤ c ⬝ᵥ u) :
    x ∈ convexHull ℝ S := by
  by_contra bad
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ S) (fin.isClosed_convexHull ℝ) bad
  let b := Pi.basisFun ℝ (Fin r)
  let c := fun i ↦ f (b i)
  have lin (v : Fin r → ℝ) : c ⬝ᵥ v = f v := by
    have he := congrArg f (b.sum_repr v)
    simp only [map_sum,map_smul,smul_eq_mul] at he
    rw [← he,dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [show (b.repr v) i = v i from rfl,mul_comm]
  obtain ⟨u,hu,ok⟩ := best c
  rw [lin,lin] at ok
  exact ((below u (subset_convexHull ℝ S hu)).trans above).not_ge ok

theorem extrema (fin : S.Finite) (ne : S.Nonempty) (c : Fin r → ℝ) :
    ∃ u ∈ S, ∃ w ∈ S, c ⬝ᵥ w ≤ c ⬝ᵥ u ∧ (∀ z ∈ S, c ⬝ᵥ z ≤ c ⬝ᵥ u) ∧
      ∀ y ∈ convexHull ℝ S, c ⬝ᵥ w ≤ c ⬝ᵥ y := by
  classical
  have pos : fin.toFinset.Nonempty := by simpa
  obtain ⟨u,hu,top⟩ := fin.toFinset.exists_max_image (fun z ↦ c ⬝ᵥ z) pos
  obtain ⟨w,hw,low⟩ := fin.toFinset.exists_min_image (fun z ↦ c ⬝ᵥ z) pos
  refine ⟨u,fin.mem_toFinset.mp hu,w,fin.mem_toFinset.mp hw,top w hw,
    fun z hz ↦ top z (fin.mem_toFinset.mpr hz),?_⟩
  have lin : IsLinearMap ℝ (fun z ↦ c ⬝ᵥ z) :=
    ⟨dotProduct_add c,fun t z ↦ dotProduct_smul t c z⟩
  exact fun y hy ↦ convexHull_min (fun z hz ↦ low z (fin.mem_toFinset.mpr hz))
    (convex_halfSpace_ge lin (c ⬝ᵥ w)) hy

end GroupOptimization.GeneralDeltaIP.Gain.Hull
