import GeneralDeltaIP.Paper4.Ports
import GeneralDeltaChallenges.AstraTerminals

/-! # Disjointness of circuit pieces inside a silent circuit -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx

open Matrix Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open PortSign PortMinor Binary Function Module
open Paper.S4

variable {E : Type} [Fintype E] {K R : Submodule ℚ (E → ℚ)}
  {v x y z d : E → ℚ} {f g : Form E} {m : ℕ} {T : Matrix (Fin m) E ℤ} {a b : E → ℤ}

open DetectionProof

def Block (K : Submodule ℚ (E → ℚ)) (v x : E → ℚ) :=
  atom K x ∧ ∀ i ∈ support x, x i = v i

def Pieces (K : Submodule ℚ (E → ℚ)) (v : E → ℚ) :=
  ∀ x, atom K x → support x ⊆ support v → ∃ y, Block K v y ∧ support y = support x

omit [Fintype E] in
theorem Block.sub (h : Block K v x) : support x ⊆ support v := by
  intro i hi
  exact fun e ↦ hi ((h.2 _ hi).trans e)

omit [Fintype E] in
theorem Block.lt (h : Block K v x) (g : Block K v y)
    (hy : ¬ support x ⊆ support y) : ¬ support y ⊆ support x := by
  intro le
  obtain ⟨t,e⟩ := h.1.2.2 _ g.1.1 le
  have ne : t ≠ 0 := by rintro rfl; exact g.1.2.1 (by simpa using e)
  apply hy
  rw [e]
  exact fun _ hi ↦ mul_ne_zero ne hi

omit [Fintype E] in
theorem Block.minus (h : Block K v x) (g : Block K v y) :
    support (x-y) ⊆ (support x \ support y) ∪ (support y \ support x) := by
  intro j hj
  by_cases hx : j ∈ support x
  · exact .inl ⟨hx,fun hy ↦ hj (sub_eq_zero.mpr ((h.2 j hx).trans (g.2 j hy).symm))⟩
  exact .inr ⟨by
    by_contra hy
    exact hj (sub_eq_zero.mpr ((not_not.mp hx).trans (not_not.mp hy).symm)),hx⟩

theorem no_overlap (p : Pieces K v) (h : Block K v x) (g : Block K v y)
    (both : (support y ∩ support x).Nonempty) : support x ⊆ support y := by
  by_contra bad
  let F := {S : Set E | ∃ w, Block K v w ∧ (support w ∩ support x).Nonempty ∧
    ¬ support x ⊆ support w ∧ support w \ support x = S}
  obtain ⟨_,⟨w,b,t,d,rfl⟩,least⟩ := Set.exists_min_image F Set.ncard F.toFinite
    ⟨_,y,g,both,bad,rfl⟩
  have ne : x-w ≠ 0 := fun e ↦ d (sub_eq_zero.mp e ▸ Set.Subset.rfl)
  obtain ⟨u,hu,_,le⟩ := inside (K.sub_mem h.1.1 b.1.1)
    (show x-w ∉ (⊥ : Submodule ℚ (E → ℚ)) from ne)
  obtain ⟨z,c,eq⟩ := p u hu (le.trans (by simpa using supp (x := w) (y := x) b.sub h.sub 1))
  have diff := h.minus b
  rw [← eq] at le
  have sub := le.trans diff
  obtain ⟨i,iw,ix⟩ := t
  have zi : i ∉ support z := fun a ↦ (sub a).elim (fun f ↦ f.2 iw) (fun f ↦ f.2 ix)
  have miss : ¬ support x ⊆ support z := fun e ↦ zi (e ix)
  have meet : (support z ∩ support x).Nonempty := by
    by_contra n
    apply b.lt c (fun e ↦ zi (e iw))
    exact fun j hj ↦ ((sub hj).resolve_left fun f ↦ n ⟨j,hj,f.1⟩).1
  have eq' : support z \ support x = support w \ support x :=
    Set.eq_of_subset_of_ncard_le (fun j hj ↦
      (sub hj.1).resolve_left fun f ↦ hj.2 f.1) (least _ ⟨z,c,meet,miss,rfl⟩)
  have cap : support (z-w) ⊆ support x := by
    intro j hj
    by_contra jx
    have zz : j ∈ support z ↔ j ∈ support w := by
      simpa only [Set.mem_sdiff,jx,not_false_eq_true,and_true] using Set.ext_iff.mp eq' j
    exact (c.minus b hj).elim (fun u ↦ u.2 (zz.mp u.1)) (fun u ↦ u.2 (zz.mpr u.1))
  obtain ⟨a,e⟩ := h.1.2.2 _ (K.sub_mem c.1.1 b.1.1) cap
  obtain ⟨j,jz,jx⟩ := meet
  have jw : j ∉ support w := ((sub jz).resolve_right fun f ↦ f.2 jx).2
  have a₁ := congrFun e i
  have a₂ := congrFun e j
  have ni : v i ≠ 0 := h.sub ix
  have nj : v j ≠ 0 := h.sub jx
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.2 i ix,b.2 i iw,
    show z i = 0 from not_not.mp zi,zero_sub] at a₁
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,h.2 j jx,c.2 j jz,
    show w j = 0 from not_not.mp jw,sub_zero] at a₂
  have one : a = 1 := mul_right_cancel₀ nj (a₂.symm.trans (one_mul _).symm)
  rw [one,one_mul] at a₁
  exact ni (by linarith)

theorem constant_on (p : Pieces K v) (hv : v ∈ K) (h : Block K v x) (w : d * v ∈ K)
    {i j : E} (hi : i ∈ support x) (hj : j ∈ support x) : d i = d j := by
  let r := d * v - d i • v
  by_contra ne
  have y : r ∈ K := by
    exact K.sub_mem w (K.smul_mem _ hv)
  have nz : r j ≠ 0 := sub_ne_zero.mpr (fun e ↦ ne (mul_right_cancel₀
    (show v j ≠ 0 from h.sub hj) (Eq.symm e)))
  have sub : support r ⊆ support v := by
    intro k hk eq
    exact hk (by simp [r,show v k = 0 from eq])
  obtain ⟨z,hz,nz',le⟩ := inside y
    (show r ∉ LinearMap.ker (LinearMap.proj j : (E → ℚ) →ₗ[ℚ] ℚ) from nz)
  obtain ⟨u,b,e⟩ := p z hz (le.trans sub)
  have cap := no_overlap p h b ⟨j,by rw [e]; exact nz',hj⟩
  rw [e] at cap
  exact le (cap hi) (sub_eq_zero.mpr rfl)

theorem slices (p : Pieces K v) (hv : v ∈ K) (w : d * v ∈ K) (c : ℚ) :
    v ∈ inactive K {i | d i = c} := by
  by_contra out
  obtain ⟨x,hx,nx,le⟩ := inside hv out
  obtain ⟨y,b,e⟩ := p x hx le
  obtain ⟨⟨i,hi,xi⟩,⟨j,hj,xj⟩⟩ := cross hx nx
  exact hj ((constant_on p hv b w (i := j) (j := i) (by rw [e]; exact xj)
    (by rw [e]; exact xi)).trans hi)

theorem mask_closed (lk : linked K) (tri : triangle K f g) (X : Set E)
    (h : silent K f g ≤ inactive K X) :
    ∀ v ∈ silent K f g, X.indicator v ∈ silent K f g := by
  rcases stablePair lk tri h with e|z
  · rcases lk X (fun x hx ↦ (show x ∈ inactive K X by rwa [e]).2) with rfl|rfl
    · intro v _; rw [Set.indicator_empty]; exact Submodule.zero_mem _
    simp
  exact z

theorem diagonal_kernel (lk : linked K) (tri : triangle K f g)
    (pieces : ∀ v, atom (silent K f g) v → Pieces K v)
    (h : ∀ v ∈ silent K f g, d * v ∈ K) : ∀ v ∈ silent K f g, d * v ∈ silent K f g := by
  have all (c : ℚ) : silent K f g ≤ inactive K {i | d i = c} :=
    of_atoms fun v a ↦ slices (pieces v a) a.1.1 (h _ a.1) c
  intro v hv
  have eq : d * v = ∑ c ∈ Finset.univ.image d, c • ({i | d i = c} : Set E).indicator v := by
    ext i
    rw [Finset.sum_apply,Finset.sum_eq_single_of_mem (d i)
      (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩)]
    · simp
    intro c _ ne
    simp [Ne.symm ne]
  rw [eq]
  exact Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ c (mask_closed lk tri _ (all c) v hv)

end GroupOptimization.GeneralDeltaIP.Astra.Approx
