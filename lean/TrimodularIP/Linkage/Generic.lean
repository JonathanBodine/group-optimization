import TrimodularIP.Linkage.Border

/-! # Choosing generic objective forms by finite perturbation -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Linkage

open Circuits Representatives Sites Sites.Projection Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ r : Fin n → ℤ} {I J S T : Finset ι}
  {x y z d : Fin n → ℝ} {i j a b : ι} {P c : Form n}

open Filter Topology

def Increasing (D : Matrix ι (Fin n) ℤ) (c : Form n) :=
  ∀ x, 0 ≤ realMat D *ᵥ x → 0 ≤ c x

omit [Fintype ι] in
theorem small_change (x : Fin n → ℝ) (c P : Form n) {U : Set ℝ} (hu : U ∈ 𝓝 (c x)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (c + t • P) x ∈ U := by
  have h : Continuous (fun t : ℝ ↦ c x + t * P x) := by fun_prop
  have ht : Tendsto (fun t : ℝ ↦ c x + t * P x) (𝓝[>] 0) (𝓝 (c x)) :=
    Tendsto.mono_left (by simpa [ContinuousAt] using h.continuousAt (x := 0)) nhdsWithin_le_nhds
  exact ht hu

omit [Fintype ι] in
theorem avoid_change (x : Fin n → ℝ) (h : c x ≠ 0 ∨ P x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (c + t • P) x ≠ 0 := by
  by_cases hc : c x = 0
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp [hc,(show 0 < t from ht).ne',h.resolve_left (not_not.mpr hc)]
  exact small_change x c P (U := {x | x ≠ 0}) (isOpen_ne.mem_nhds hc)

omit [Fintype ι] in
theorem perturb (hm : MassRows D F γ) (c : Form n) (x : Fin n → ℝ) (hx : c x < 1)
    (W : Finset (Fin n → ℝ)) :
    ∃ f : Form n, (∀ y, 0 ≤ realMat D *ᵥ y → c y ≤ f y) ∧ f x < 1 ∧
      ∀ y ∈ W, y ≠ 0 → f y ≠ 0 := by
  induction W using Finset.induction_on with
  | empty => exact ⟨c,fun _ _ ↦ le_rfl,hx,by simp⟩
  | @insert y W _ ih =>
    obtain ⟨f,hf,hx',hn⟩ := ih
    by_cases hy : y = 0
    · exact ⟨f,hf,hx',fun z hz hne ↦ hn z ((mem_insert.mp hz).resolve_left
        (fun h ↦ hne (h.trans hy))) hne⟩
    have hne : realMat D *ᵥ y ≠ 0 := fun h ↦ hy (hm.rounding.injective (by simpa using h))
    obtain ⟨i,hi⟩ := exists_coord hne
    let P := position D i
    have hw (z : ↥(insert y W)) : ∀ᶠ t : ℝ in 𝓝[>] 0, z.val ≠ 0 → (f + t • P) z.val ≠ 0 := by
      by_cases hz : z.val = 0
      · simp [hz]
      have he : f z.val ≠ 0 ∨ P z.val ≠ 0 := by
        rcases mem_insert.mp z.property with h|h
        · right;rw [h];exact hi
        exact .inl (hn _ h hz)
      exact (avoid_change _ he).mono fun _ h _ ↦ h
    obtain ⟨t,⟨ht,hxt⟩,hp⟩ := (((eventually_all.mpr hw).and
      (small_change x f P (Iio_mem_nhds hx'))).and self_mem_nhdsWithin).exists
    refine ⟨f + t • P,fun z hz ↦ (hf z hz).trans ?_,hxt,fun z hz ↦ ht ⟨z,hz⟩⟩
    exact le_add_of_nonneg_right (mul_nonneg (show 0 < t from hp).le (hz i))

theorem makeGeneric (hm : MassRows D F γ) (c : Form n) (x : Fin n → ℝ) (hx : c x < 1) :
    ∃ f : Form n, (∀ y, 0 ≤ realMat D *ᵥ y → c y ≤ f y) ∧ f x < 1 ∧ Generic D f := by
  have ex (Z : Set ι) : ∃ y, Fixed D Z y ∧ ((∃ v, Fixed D Z v ∧ v ≠ 0) → y ≠ 0) := by
    by_cases h : ∃ v, Fixed D Z v ∧ v ≠ 0
    · obtain ⟨v,hv,hv'⟩ := h
      exact ⟨v,hv,fun _ ↦ hv'⟩
    exact ⟨0,fun _ _ ↦ map_zero _,fun e ↦ (h e).elim⟩
  choose y hy hy' using ex
  obtain ⟨f,hf,hx',hn⟩ := perturb hm c x hx (univ.image y)
  exact ⟨f,hf,hx',fun Z he v hv ↦ by
    by_contra h
    exact hn _ (mem_image_of_mem y (mem_univ Z)) (hy' Z ⟨v,hv,h⟩) (he _ (hy Z))⟩

end GroupOptimization.TrimodularIP.Linkage
