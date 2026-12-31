import GeneralDeltaChallenges.PortVolumes

/-! # Passing from column lists to sets up to sign -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Schur

theorem volumeRange : VolumeRange := by
  intro ι E _ _ M
  ext d
  constructor
  · rintro ⟨nz,N,h,eq⟩
    choose f hf using h
    have same : M.submatrix id f = N := Matrix.ext fun i j ↦ congrFun (hf j) i
    exact ⟨nz,f,by rw [same,eq]⟩
  rintro ⟨nz,f,eq⟩
  exact ⟨nz,M.submatrix id f,fun j ↦ ⟨f j,rfl⟩,eq⟩

theorem permitted : Permitted := by
  intro ι _ _ M D nz ok
  have existsSign (j : ι) : ∃ a : ℚ, |a| = 1 ∧ a • M.col j ∈ D := by
    rcases ok j with zero | pos | neg
    · exact (nz (det_eq_zero_of_column_eq_zero j (fun i ↦ congrFun zero i))).elim
    · exact ⟨1,abs_one,by simpa using pos⟩
    exact ⟨-1,by simp,by simpa using neg⟩
  choose s unit mem using existsSign
  refine ⟨abs_ne_zero.mpr nz,M * diagonal s,fun j ↦ ?_,?_⟩
  · have eq : (M * diagonal s).col j = s j • M.col j := by
      funext i
      simp [mul_diagonal,mul_comm]
    rw [eq]
    exact mem j
  rw [det_mul,det_diagonal,abs_mul,Finset.abs_prod]
  simp [unit]

theorem of_permits {ι : Type} [Fintype ι] [DecidableEq ι] {S T : Set (ι → ℚ)}
    (h : ∀ x ∈ S, permits T x) : volumes S ⊆ volumes T := by
  rintro _ ⟨nz,M,mem,rfl⟩
  exact permitted (M := M) (abs_ne_zero.mp nz) (fun j ↦ h _ (mem j))

end GroupOptimization.GeneralDeltaIP.PortMinor
