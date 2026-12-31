import GeneralDeltaChallenges.ZeroExtend
import GeneralDeltaIP.Descent.Basic
import GeneralDeltaIP.Saturation.RankLoss
import GeneralDeltaIP.Regularity.Closure

/-! # Zero columns preserve the normalized spectrum and binary distance

Every nonzero full minor uses only the original labels. Restriction to
those labels therefore preserves the content as well as each nonzero
magnitude. The resulting equality of caps gives exact binary projection.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Binary

open Module Matrix Cap Saturation

variable {ι : Type} (S : Set ι) (U : Submodule ℚ (S → ℚ))

theorem project_padded : project (padded S U) S = U := by
  classical
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_cutSum.mp hy).1
  intro hx
  let y : ι → ℚ := fun i ↦ if h : i ∈ S then x ⟨i,h⟩ else 0
  have onS : restrictCoords ℚ S y = x := by funext i; simp [y]
  refine mem_project.mpr ⟨y, mem_cutSum.mpr ⟨onS.symm ▸ hx, ?_⟩, onS⟩
  rw [Submodule.mem_bot]
  funext i
  simp [y, show i.val ∉ S from i.property]

theorem project_padded_compl : project (padded S U) Sᶜ = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨y, hy, rfl⟩
  exact (mem_cutSum.mp hy).2

private theorem minor_supported {r : ℕ} {A : Matrix (Fin r) ι ℤ}
    (hA : Presents A (padded S U)) {I : Fin r → ι} (hi : magnitude A I ≠ 0) :
    ∀ j, I j ∈ S := by
  intro j
  by_contra hj
  apply Int.natAbs_ne_zero.mp hi
  apply det_eq_zero_of_column_eq_zero j
  intro k
  have hk : (fun i ↦ (A k i : ℚ)) ∈ padded S U := by
    rw [← hA.2]
    exact Submodule.subset_span ⟨k, rfl⟩
  have hz := (mem_cutSum.mp hk).2
  rw [Submodule.mem_bot] at hz
  exact Int.cast_eq_zero.mp (show (A k (I j) : ℚ) = 0 from congrFun hz ⟨I j,hj⟩)

variable [Fintype ι] [Fintype S]

theorem spectrum_padded : spectrum (padded S U) = spectrum U := by
  classical
  obtain ⟨A,hA⟩ := exists_presentation (padded S U)
  let B := A.submatrix id (fun i : S ↦ i.val)
  have hB : Presents B U := by
    have hr : finrank ℚ (project (padded S U) S) = finrank ℚ (padded S U) := by
      rw [project_padded, padded, finrank_cutSum, finrank_bot, add_zero]
    simpa only [project_padded] using presents_project_of_full_rank hA S hr
  have hc : content A = content B := by
    apply Nat.dvd_antisymm
    · exact Finset.dvd_gcd fun J _ ↦ content_dvd A (fun j ↦ (J j).val)
    refine Finset.dvd_gcd fun I _ ↦ ?_
    by_cases hi : magnitude A I = 0
    · rw [hi]; exact dvd_zero _
    exact content_dvd B (fun j ↦ ⟨I j,minor_supported S U hA hi j⟩)
  rw [hA.spectrum_eq, hB.spectrum_eq]
  ext d
  constructor
  · rintro ⟨hne,I,rfl⟩
    have hs := minor_supported S U hA ((normalized_ne_zero_iff A I).mp hne)
    refine ⟨hne,fun j ↦ ⟨I j,hs j⟩,?_⟩
    rw [normalized, normalized, hc]
    rfl
  rintro ⟨hne,J,rfl⟩
  refine ⟨hne,fun j ↦ (J j).val,?_⟩
  rw [normalized, normalized, hc]
  rfl

theorem padded_eq : Padded := by
  classical
  intro ι _ S _ U
  have cap : rho (padded S U) = rho U := by rw [rho, spectrum_padded, rho]
  refine ⟨cap, le_antisymm ?_ ?_⟩
  · have hz : d₂ (⊥ : Submodule ℚ (↥(Sᶜ) → ℚ)) = 0 :=
      d₂_eq_zero_of_cap_one (by simp)
    have h := d₂_le_project_add_cutOrder (padded S U) S
    rw [cutOrder, project_padded, project_padded_compl, hz, padded, finrank_cutSum,
      Nat.sub_self, add_zero, add_zero] at h
    exact h
  have he := (project_of_rho_eq (padded S U) S (by rw [project_padded, cap])).1
  have h := regularDistance_project_le (modTwo (padded S U)) S
  rw [he, project_padded] at h
  exact h

end GroupOptimization.GeneralDeltaIP.Binary
