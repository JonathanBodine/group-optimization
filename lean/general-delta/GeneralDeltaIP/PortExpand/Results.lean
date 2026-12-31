import GeneralDeltaChallenges.PortExpand

/-! # The rows of an expanded matrix span the rebuilt space -/

namespace GroupOptimization.GeneralDeltaIP.PortMap

open Matrix PortMinor
open scoped Classical

variable {I Y : Type} {E : I → Type} {p : I → ℕ} {t : ℕ}

private noncomputable def includeBlock (i : I) : (E i → ℚ) →ₗ[ℚ] (Labels E Y → ℚ) where
  toFun x := Sum.elim (fun j ↦ if h : i = j.1 then x (h.symm ▸ j.2) else 0) 0
  map_add' := by
    intro x y
    ext (⟨j,k⟩|l)
    · by_cases h : i = j <;> simp [h]
    simp
  map_smul' := by
    intro c x
    ext (⟨j,k⟩|l)
    · by_cases h : i = j <;> simp [h]
    simp

private theorem core_le [Fintype I] (D : Boards E p) (A : Matrix (Fin t) (Ports I Y) ℚ) :
    core ℚ D ≤ Display.space (expanded (parts D A) (plain A)) := by
  let M := expanded (parts D A) (plain A)
  have sub (i : I) : spanRows ℚ (D i).T ≤ (Display.space M).comap (includeBlock i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    apply Submodule.subset_span
    refine ⟨.inr ⟨i,r⟩,?_⟩
    funext j
    cases j <;> rfl
  rintro z ⟨outside,inside⟩
  have eq : z = ∑ i, includeBlock i (blockWord ℚ z i) := by
    funext j
    rw [Finset.sum_apply]
    rcases j with ⟨i,k⟩|y
    · rw [Finset.sum_eq_single i]
      · simp [includeBlock,blockWord]
      · intro j _ ne
        simp [includeBlock,ne]
      simp
    simp [includeBlock,outside]
  rw [eq]
  exact Submodule.sum_mem _ fun i _ ↦ sub i (inside i)

theorem expand : Expand := by
  intro I Y _ _ E _ p D t A
  let M := expanded (parts D A) (plain A)
  have pub (r : Fin t) : M.row (.inl r) = install ℚ D (A.row r) := by
    funext j
    cases j <;> rfl
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨r|⟨i,r⟩,rfl⟩
    · exact le_sup_right (b := (Display.space A).map (install ℚ D))
        ⟨_,Submodule.subset_span ⟨r,rfl⟩,(pub r).symm⟩
    apply (show core ℚ D ≤ rebuild ℚ D (Display.space A) from le_sup_left)
    refine ⟨fun _ ↦ rfl,fun j ↦ ?_⟩
    by_cases h : i = j
    · subst j
      apply Submodule.subset_span
      exact ⟨r,by funext k; simp [blockWord,expanded,privateRows,parts]⟩
    have zero : blockWord ℚ (M.row (.inr ⟨i,r⟩)) j = 0 := by
      funext k
      simp [M,blockWord,expanded,privateRows,h]
    exact zero.symm ▸ Submodule.zero_mem _
  refine sup_le (core_le D A) ?_
  rw [Submodule.map_le_iff_le_comap]
  apply Submodule.span_le.mpr
  rintro _ ⟨r,rfl⟩
  exact Submodule.subset_span ⟨_,pub r⟩

end GroupOptimization.GeneralDeltaIP.PortMap
