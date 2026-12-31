import GeneralDeltaChallenges.PortAtoms

/-! # Minimal supports outside a subspace -/

namespace GroupOptimization.GeneralDeltaIP.PortSign

open Function
open scoped Classical

variable {ι : Type} [Fintype ι] {K H : Submodule ℚ (ι → ℚ)} {x y : ι → ℚ}

namespace DetectionProof

omit [Fintype ι] in
theorem supp {A : Set ι} (hx : support x ⊆ A) (hy : support y ⊆ A) (t : ℚ) :
    support (y - t • x) ⊆ A := by
  intro i hi
  by_contra ha
  have zx : x i = 0 := by_contra fun ne ↦ ha (hx ne)
  have zy : y i = 0 := by_contra fun ne ↦ ha (hy ne)
  exact hi (by simp [zx,zy])

omit [Fintype ι] in
/-- Wherever vanishing on one coordinate forces membership in H, all the
coordinate readings are proportional to the same nonzero reading modulo H. -/
theorem proportional {A J : Set ι} (ne : J.Nonempty)
    (hit : ∀ z ∈ K, support z ⊆ A → z ∉ H → J ⊆ support z)
    (hx : x ∈ K) (sx : support x ⊆ A) (out : x ∉ H)
    (hy : y ∈ K) (sy : support y ⊆ A) :
    ∃ t : ℚ, ∀ j ∈ J, y j = t * x j := by
  obtain ⟨i,hi⟩ := ne
  have elim (j) (hj : j ∈ J) : y - (y j / x j) • x ∈ H := by
    by_contra no
    have nz : x j ≠ 0 := hit x hx sx out hj
    exact hit _ (K.sub_mem hy (K.smul_mem _ hx)) (supp sx sy _) no hj
      (sub_eq_zero.mpr (div_mul_cancel₀ _ nz).symm)
  refine ⟨y i / x i,fun j hj ↦ ?_⟩
  have eq : y j / x j = y i / x i := by
    by_contra ne
    apply out
    apply (H.smul_mem_iff (sub_ne_zero.mpr ne)).mp
    rw [sub_smul]
    simpa only [sub_sub_sub_cancel_left] using H.sub_mem (elim i hi) (elim j hj)
  rw [← eq, div_mul_cancel₀ _ (show x j ≠ 0 from hit x hx sx out hj)]

theorem inside (hx : x ∈ K) (out : x ∉ H) :
    ∃ y, atom K y ∧ y ∉ H ∧ support y ⊆ support x := by
  let F : Set (Set ι) := {A | A ⊆ support x ∧ ∃ y ∈ K, y ∉ H ∧ support y = A}
  obtain ⟨A,⟨sub,y,hy,ny,rfl⟩,minA⟩ :=
    Set.exists_min_image F Set.ncard F.toFinite ⟨support x,Set.Subset.rfl,x,hx,out,rfl⟩
  have nz : y ≠ 0 := fun e ↦ ny (e.symm ▸ H.zero_mem)
  have full (z) (hz : z ∈ K) (sz : support z ⊆ support y) (no : z ∉ H) :
      support y ⊆ support z :=
    (Set.eq_of_subset_of_ncard_le sz (minA _ ⟨sz.trans sub,z,hz,no,rfl⟩)).symm.subset
  refine ⟨y,⟨hy,nz,?_⟩,ny,sub⟩
  intro z hz sz
  have ne : (support y).Nonempty := Function.ne_iff.mp nz
  obtain ⟨t,ht⟩ := proportional ne full hy Set.Subset.rfl ny hz sz
  refine ⟨t,?_⟩
  funext i
  by_cases hi : i ∈ support y
  · exact ht i hi
  have zy : y i = 0 := by_contra fun h ↦ hi h
  have zz : z i = 0 := by_contra fun h ↦ hi (sz h)
  simp [zy,zz]

theorem of_atoms (h : ∀ x, atom K x → x ∈ H) : K ≤ H := by
  intro x hx
  by_contra no
  obtain ⟨y,hy,ny,_⟩ := inside hx no
  exact ny (h y hy)

end DetectionProof

theorem detect (h : H < K) : ∃ x, atom K x ∧ x ∉ H := by
  by_contra! no
  exact h.not_ge (DetectionProof.of_atoms no)

end GroupOptimization.GeneralDeltaIP.PortSign
