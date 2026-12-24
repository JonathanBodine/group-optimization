import TrimodularIP.Representatives.SwitchBound

/-! # Dropping components with trivial character

Work on the ordinary kernel where the exterior row vanishes. Projection
of a union of whole components here is exactly restriction to its complement.
-/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Representatives

open Matrix Finset Function Circuits Sites
open scoped Classical

variable {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
  {I : Finset ι} {p : ℕ} {r q : ι → ℤ}
  {c : ι → Fin p} {a b : Fin p} {L : ι → ι} {i j k : ι}
  {F : ι → ι → ℤ} {G : Fin p → ι → ℤ} {d : Fin p} {S : Set ι}
  {h : ι → ℤ} {b₀ : (ι → ℝ) →ₗ[ℝ] ℝ} {δ β : ℝ}
  {W : Submodule ℝ (ι → ℝ)} {D : Set ι} {i : ι}

def trivialPositions (W : Submodule ℝ (ι → ℝ)) (p : ℕ) (h : ι → ℤ) : Set ι :=
  {i | (∃ x ∈ W, x i ≠ 0) ∧ Balanced W p h (piece W i)}

theorem trivial_closed (hv : UnitSpace W) (hi : i ∈ trivialPositions W p h) :
    piece W i ⊆ trivialPositions W p h := by
  intro j hj
  have he := piece_eq hv hj
  obtain ⟨q,hq,_,hj'⟩ := hj
  exact ⟨⟨_,hq.elementary.mem,by simpa using hj'⟩, by rw [← he]; exact hi.2⟩

theorem trivial_balanced (hv : UnitSpace W) (p : ℕ) (h : ι → ℤ) :
    Balanced W p h (trivialPositions W p h) := by
  intro v hm hs
  apply fromConformal hv hm (G := neutral p h)
  intro q hq hc
  obtain ⟨i,hi⟩ := exists_coord hq.elementary.ne
  have hi' : i ∈ trivialPositions W p h := hs (by simpa using hc.subset hi)
  exact hi'.2 q hq.elementary.mem (circuit_piece hq (by simpa using hi))

omit [Fintype ι] in
theorem hide_eq_self {α : Type} [Zero α] {x : ι → α} (hs : support x ⊆ Dᶜ) :
    hide D x = x := by
  ext i
  by_cases hi : i ∈ D
  · rw [hide_of_mem _ hi]
    exact (not_ne_iff.mp fun h ↦ hs h hi).symm
  exact hide_of_notMem _ hi

omit [Fintype ι] in
theorem project_comm (W : Submodule ℝ (ι → ℝ)) (D S : Set ι) :
    project (project W D) S = project (project W S) D := by
  rw [project_project,project_project,Set.union_comm]

theorem project_trivial (hv : UnitSpace W) (hD : D = trivialPositions (inside W S) p h) :
    inside (project W D) S = inside (inside W S) Dᶜ := by
  have hd : D ⊆ S := by
    intro i hi
    rw [hD] at hi
    obtain ⟨x,hx,hix⟩ := hi.1
    exact (mem_inside.mp hx).2 hix
  ext x
  rw [mem_inside, mem_inside]
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨y,hy,rfl⟩ := mem_project.mp hx
    have hy' : y ∈ inside W S := by
      refine mem_inside.mpr ⟨hy,fun i hi ↦ ?_⟩
      by_cases hi' : i ∈ D
      · exact hd hi'
      exact hs (by simpa [mem_support,hi'] using hi)
    refine ⟨hide_components (unit_inside hv _) ?_ hy',by
      rw [hide_support]; exact fun _ h ↦ h.2⟩
    rw [hD]
    exact fun _ h ↦ trivial_closed (unit_inside hv _) h
  · rintro ⟨hx,hs⟩
    exact ⟨mem_project.mpr ⟨_,(mem_inside.mp hx).1,hide_eq_self hs⟩,(mem_inside.mp hx).2⟩

theorem working_after_drop (hv : UnitSpace W)
    (hD : D = trivialPositions W p h) {k : ι → ℤ}
    (hk : ∀ q, realVec q ∈ W → k ⬝ᵥ hide D q ≡ h ⬝ᵥ q [ZMOD p]) :
    Working (inside W Dᶜ) p k := by
  intro i hi
  obtain ⟨x,hx,hi⟩ := hi
  obtain ⟨hm,hs⟩ := mem_inside.mp hx
  have hn : i ∉ D := hs hi
  have ht : ¬Balanced W p h (piece W i) := fun h' ↦ hn (hD.symm ▸ ⟨⟨x,hm,hi⟩,h'⟩)
  unfold Balanced at ht
  push Not at ht
  obtain ⟨v,hv',hsv,hne⟩ := ht
  have sub : piece W i ⊆ Dᶜ := by
    intro j hj hj'
    rw [hD] at hj'
    exact hn (hD.symm ▸ trivial_closed hv hj' (piece_symm hj))
  have sub' : piece W i ⊆ piece (inside W Dᶜ) i := by
    rintro j ⟨q,hq,hqi,hqj⟩
    exact ⟨q,circuit_restrict hq ((circuit_piece hq hqi).trans sub),hqi,hqj⟩
  refine ⟨v,mem_inside.mpr ⟨mem_inside.mpr ⟨hv',by simpa using hsv.trans sub⟩,
    by simpa using hsv.trans sub'⟩,?_⟩
  have he := hk v hv'
  rw [hide_eq_self (hsv.trans sub)] at he
  exact fun h' ↦ hne (he.dvd_iff.mp h')

theorem ColoringSetup.reduce (s : ColoringSetup V I p r)
    (hr : ∀ i ∈ S, r i = 0) (hd : Descends V I p (gain I r) h)
    (hc : Prices (inside (project V I) S) p h b₀ δ β) :
    ∃ D k, D ⊆ S ∧ Disjoint D (I : Set ι) ∧
      ColoringProblem (project V D) I p r k S b₀ δ β := by
  let W := project V I
  let U := inside W S
  let D := trivialPositions U p h
  have hv := unit_project s.unit I
  have hu := unit_inside hv S
  have hs : D ⊆ S := by
    intro i hi
    obtain ⟨x,hx,hix⟩ := hi.1
    exact (mem_inside.mp hx).2 hix
  have hi : Disjoint D (I : Set ι) := by
    refine Set.disjoint_left.mpr fun i hi hi' ↦ ?_
    obtain ⟨x,hx,hix⟩ := hi.1
    exact hix (project_zero (mem_inside.mp hx).1 hi')
  have ht : Balanced W p h D := fun v hm hsub ↦ trivial_balanced hu p h v
    (mem_inside.mpr ⟨hm,by simpa using hsub.trans hs⟩) hsub
  obtain ⟨k,_,hk⟩ := characterDescent hv s.pos ht
  have hg (i) (hi' : i ∈ D) : gain I r i = 0 := by
    have hn : i ∉ I := fun h ↦ Set.disjoint_left.mp hi hi' h
    simp [gain,indicatorRow,hn,hr i (hs hi')]
  have hk' : Descends (project V D) I p (gain I r) k := by
    intro q hq
    obtain ⟨v,hv',rfl⟩ := latticeLift s.unit hq
    have hw : realVec (hide (I : Set ι) v) ∈ W := by rw [← hide_realVec]; exact hide_mem _ hv'
    rw [dot_hide hg,hide_hide,Set.union_comm,← hide_hide]
    exact (hk _ hw).trans (hd _ hv')
  have hw : inside (project (project V D) I) S = inside U Dᶜ := by
    rw [project_comm]
    exact project_trivial hv (show D = trivialPositions (inside W S) p h from rfl)
  refine ⟨D,k,hs,hi,⟨⟨unit_project s.unit _,s.modulus,s.exterior,?_,?_,?_⟩,?_,hk',?_,?_⟩⟩
  · intro q hq
    obtain ⟨v,hv',rfl⟩ := project_lift s.unit hq
    rw [dot_hide hg]
    exact s.bound _ hv'
  · obtain ⟨x,hx,hn,he⟩ := s.positive
    exact ⟨x,mem_project.mpr ⟨_,hx,hide_eq_self (by rw [he]; exact Set.disjoint_left.mp hi.symm)⟩,
      hn,he⟩
  · intro q hq
    exact hk'.vanish (mem_inside.mp hq).1 (by simpa using (mem_inside.mp hq).2)
  · intro q hq
    have hs' : support q ⊆ S := by simpa using (mem_inside.mp hq).2
    rw [← dot_hide hr,hide_eq_zero.mpr hs',dotProduct_zero]
  · rw [hw]
    exact working_after_drop hu rfl fun v hm ↦ hk v (mem_inside.mp hm).1
  · rw [hw]
    refine ⟨fun x hx ↦ hc.nonneg _ (mem_inside.mp hx).1,?_,hc.pos,hc.gap⟩
    intro q hq hn he
    have hq' := circuit_inside hq
    apply hc.pays q hq' hn
    have e := hk q (mem_inside.mp hq'.elementary.mem).1
    rw [hide_eq_self (by simpa using (mem_inside.mp hq.elementary.mem).2 : support q ⊆ Dᶜ)] at e
    exact fun h' ↦ he (e.dvd_iff.mpr h')

end GroupOptimization.TrimodularIP.Representatives
