import GroupOptimization.GroupConstrainedIP.Lemmas.IntegralBases

/-!
# Short sums of conformal circuits

Start at an ordinary integer optimum. Every subcollection of a conformal
decomposition stays inside the coordinate box, and omitting steps cannot
increase the cost. A short subcollection preserves the group label.
-/

noncomputable section
namespace GroupOptimization.GroupConstrainedIP.Decomposition
open Matrix Polyhedra Finset IP
open scoped Classical

variable {ι G : Type*} [AddCommGroup G]

private def sums [DecidableEq G] (a : ι → G) (s : Finset ι) : Finset G :=
  s.powerset.image fun t ↦ ∑ i ∈ t, a i

private theorem mem_sums [DecidableEq G] {a : ι → G} {s : Finset ι} {g : G} :
    g ∈ sums a s ↔ ∃ t ⊆ s, ∑ i ∈ t, a i = g := by
  simp [sums]

/-- Every realizable sum has a representation strictly shorter than the number
of different subset sums. An extra term is needed only if that number grows. -/
private theorem short_representation [DecidableEq G] (a : ι → G) (s : Finset ι) :
    ∀ g ∈ sums a s, ∃ t ⊆ s, (∑ i ∈ t, a i) = g ∧ t.card < (sums a s).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro g hg
    obtain ⟨t, ht, rfl⟩ := mem_sums.mp hg
    refine ⟨t, ht, rfl, ?_⟩
    rw [Finset.subset_empty.mp ht, card_empty]
    exact card_pos.mpr ⟨_, hg⟩
  | @insert i s hi ih =>
    intro g hg
    have hsub : sums a s ⊆ sums a (insert i s) := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := mem_sums.mp hx
      exact mem_sums.mpr ⟨w, hw.trans (subset_insert _ _), rfl⟩
    by_cases old : g ∈ sums a s
    · obtain ⟨t, ht, he, hc⟩ := ih _ old
      exact ⟨t, ht.trans (subset_insert _ _), he, hc.trans_le (card_le_card hsub)⟩
    have grow : (sums a s).card < (sums a (insert i s)).card :=
      card_lt_card ⟨hsub, fun h ↦ old (h hg)⟩
    obtain ⟨u, hu, rfl⟩ := mem_sums.mp hg
    have hmem : i ∈ u := by
      by_contra no
      apply old
      refine mem_sums.mpr ⟨u, ?_, rfl⟩
      intro j hj
      exact (mem_insert.mp (hu hj)).resolve_left fun e ↦ no (e ▸ hj)
    have hle : u.erase i ⊆ s := by
      intro j hj
      exact (mem_insert.mp (hu (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
    obtain ⟨t, ht, he, hc⟩ := ih _ (mem_sums.mpr ⟨_, hle, rfl⟩)
    have hnot : i ∉ t := fun h ↦ hi (ht h)
    refine ⟨insert i t, insert_subset_insert i ht, ?_, ?_⟩
    · rw [sum_insert hnot, he, add_sum_erase _ _ hmem]
    · rw [card_insert_of_notMem hnot]
      omega

/-- Fewer than the group order many summands suffice to retain the total label. -/
theorem short_subsum [Fintype G] (a : ι → G) (s : Finset ι) :
    ∃ t ⊆ s, (∑ i ∈ t, a i) = ∑ i ∈ s, a i ∧ t.card < Fintype.card G := by
  classical
  obtain ⟨t, ht, he, hc⟩ :=
    short_representation a s _ (mem_sums.mpr ⟨s, subset_rfl, rfl⟩)
  exact ⟨t, ht, he, hc.trans_le (card_le_univ _)⟩

variable {p n : ℕ}

private def linearValue {H : Type} [AddCommGroup H] (a : Fin n → H) : Vec ℤ n →+ H where
  toFun := evaluate a
  map_zero' := by simp [evaluate]
  map_add' x y := by simp [evaluate, add_smul, sum_add_distrib]

private theorem to_sign {a b : Vec ℤ n} (h : Ports.Within a b) : ConformalTo a b := by
  intro i
  have := h i
  exact ⟨by omega, mul_nonneg_iff.mpr (by omega)⟩

theorem step_kernel {T : Mat ℤ p n} {f : Vec ℤ n} (h : Circuit (kernel T) f) :
    T *ᵥ f = 0 := by
  have h' : Circuits.realMat T *ᵥ intVec ℝ f = 0 := h.2.1
  ext j
  have : ((T *ᵥ f) j : ℝ) = 0 :=
    ((Int.castRingHom ℝ).map_mulVec T f j).trans (congrFun h' j)
  exact_mod_cast this

theorem steps {T : Mat ℤ p n} (ht : TotallyUnimodular T)
    (z : Vec ℤ n) (hz : T *ᵥ z = 0) :
    ∃ l : List (Vec ℤ n), l.sum = z ∧ ∀ c ∈ l, Circuit (kernel T) c ∧ Ports.Within c z := by
  have hz' : intVec ℝ z ∈ kernel T := by
    change Circuits.realMat T *ᵥ intVec ℝ z = 0
    exact funext fun j ↦ ((Int.castRingHom ℝ).map_mulVec T z j).symm.trans (by rw [hz]; simp)
  obtain ⟨bound,expand⟩ := (conformalDecomposition _ _ (of_kernel T).rational).2 _ T ht rfl
  obtain ⟨k,_,f,a,⟨hf,he⟩,_⟩ := expand z hz'
  let J := (i : Fin k) × Fin (a i)
  let F (j : J) := f j.1
  refine ⟨univ.toList.map F,?_,?_⟩
  · rw [sum_map_toList, Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin]
    ext i
    have h := congrFun he i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,intVec] at h
    simp only [Finset.sum_apply,nsmul_eq_mul]
    exact_mod_cast h.symm
  · intro c hc
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
    have h := hf j.1
    refine ⟨h.1,Ports.ConformalWithin ?_ (bound _ h.1)⟩
    intro i
    refine ⟨fun hi ↦ (h.2 i).1 (by simp [intVec,hi]),?_⟩
    change 0 ≤ f j.1 i * z i
    rw [mul_comm]
    exact_mod_cast (show (0 : ℝ) ≤ (z i : ℝ) * f j.1 i from (h.2 i).2)

section
variable {H : Type} [AddCommGroup H] [Fintype H] (P : Instance p n H)

omit [AddCommGroup H] [Fintype H] in
private theorem add_step {x y d : Vec ℤ n} (hx : P.Contains x) (hy : P.Contains y)
    (hd : P.T *ᵥ d = 0) (hc : Ports.Within d (y-x)) : P.Contains (x+d) := by
  refine ⟨by rw [mulVec_add, hx.1, hd, add_zero], ?_, ?_⟩
  · intro i b h
    have := hx.2.1 i b h
    have := hy.2.1 i b h
    have := hc i
    simp only [Pi.sub_apply, Pi.add_apply] at *
    omega
  · intro i b h
    have := hx.2.2 i b h
    have := hy.2.2 i b h
    have := hc i
    simp only [Pi.sub_apply, Pi.add_apply] at *
    omega

def Short (d : Vec ℤ n) : Prop :=
  ∃ cs : List (Vec ℤ n), cs.length ≤ Fintype.card H - 1 ∧ cs.sum = d ∧
    ∀ c ∈ cs, Circuit (kernel P.T) c ∧ ConformalTo c d

omit [AddCommGroup H] in
theorem short_bound (hT : TotallyUnimodular P.T) {d : Vec ℤ n} (hd : Short P d)
    (j : Fin n) : |d j| ≤ (↑(Fintype.card H - 1) : ℤ) := by
  obtain ⟨cs, hlen, rfl, hc⟩ := hd
  have h (i : Fin cs.length) : |cs.get i j| ≤ 1 :=
    ((conformalDecomposition _ _ (of_kernel P.T).rational).2 _ _ hT rfl).1 _ (hc _ (cs.get_mem i)).1 j
  have he : ∑ i, cs.get i = cs.sum := by rw [← Fin.sum_ofFn, List.ofFn_get]
  rw [← he,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ ↦ h i)).trans ?_)
  simpa using hlen

theorem compress (hT : TotallyUnimodular P.T) {x₀ y : Vec ℤ n}
    (h₀ : P.Contains x₀ ∧ ∀ y, P.Contains y → evaluate P.c x₀ ≤ evaluate P.c y)
    (hy : P.Feasible y) :
    ∃ x, P.Feasible x ∧ evaluate P.c x ≤ evaluate P.c y ∧ Short P (x - x₀) := by
  have hk : P.T *ᵥ (y - x₀) = 0 := by rw [mulVec_sub, hy.1.1, h₀.1.1, sub_self]
  obtain ⟨cs, hsum, hcs⟩ := steps hT _ hk
  let f : Fin cs.length → Vec ℤ n := cs.get
  have he : ∑ i, f i = y - x₀ := by
    rw [← Fin.sum_ofFn, List.ofFn_get]
    exact hsum
  have hcir (i) : Circuit (kernel P.T) (f i) := (hcs _ (cs.get_mem i)).1
  have hconf (i) : Ports.Within (f i) (y - x₀) := (hcs _ (cs.get_mem i)).2
  obtain ⟨t, ht, hg, hlen⟩ := short_subsum (fun i ↦ linearValue P.γ (f i)) univ
  let d := ∑ i ∈ t, f i
  have hd : Ports.Within d (y - x₀) := by
    have h := Ports.conformal_subsum (c := f) (fun i _ ↦ hconf i) ht
    rw [he] at h
    exact h
  have hd₀ : P.T *ᵥ d = 0 := by
    unfold d
    rw [mulVec_sum]
    exact sum_eq_zero fun i _ ↦ step_kernel (hcir i)
  have hnonneg (i) : 0 ≤ linearValue P.c (f i) := by
    have h : linearValue P.c x₀ ≤ linearValue P.c (x₀ + f i) :=
      h₀.2 _ (add_step P h₀.1 hy.1 (step_kernel (hcir i)) (hconf i))
    simpa only [map_add, le_add_iff_nonneg_right] using h
  have hcost : linearValue P.c d ≤ linearValue P.c (y - x₀) := by
    rw [← he]
    unfold d
    rw [map_sum, map_sum]
    exact sum_le_sum_of_subset_of_nonneg ht (fun i _ _ ↦ hnonneg i)
  have hlabel : linearValue P.γ d = linearValue P.γ (y - x₀) := by
    rw [← he]
    unfold d
    rw [map_sum, map_sum]
    exact hg
  refine ⟨x₀ + d, ⟨add_step P h₀.1 hy.1 hd₀ hd, ?_⟩, ?_, ?_⟩
  · change linearValue P.γ (x₀+d) = P.r
    rw [map_add, hlabel, map_sub, add_sub_cancel]
    exact hy.2
  · change linearValue P.c (x₀+d) ≤ linearValue P.c y
    rw [map_add, add_comm, ← le_sub_iff_add_le, ← map_sub]
    exact hcost
  · rw [add_sub_cancel_left]
    refine ⟨t.toList.map f, ?_, ?_, ?_⟩
    · rw [List.length_map, length_toList]
      omega
    · exact sum_map_toList _ _
    · intro v hv
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      refine ⟨hcir i,to_sign ?_⟩
      simpa only [sum_singleton] using Ports.conformal_subsum
        (c := f) (s := t) (fun k _ ↦ hconf k) (singleton_subset_iff.mpr (mem_toList.mp hi))

theorem proximity (hT : TotallyUnimodular P.T) {x₀ : Vec ℤ n}
    (h₀ : P.Contains x₀ ∧ ∀ y, P.Contains y → evaluate P.c x₀ ≤ evaluate P.c y)
    (attainable : ∃ y, P.Feasible y) :
    ∃ x, P.Correct (.optimal x) ∧ Short P (x - x₀) ∧
      ∀ j, |x j - x₀ j| ≤ (↑(Fintype.card H - 1) : ℤ) := by
  let R : ℤ := ↑(Fintype.card H - 1)
  let S := {x | P.Feasible x ∧ Short P (x - x₀)}
  have hfin : S.Finite := by
    refine (Set.finite_Icc (fun j ↦ x₀ j - R) (fun j ↦ x₀ j + R)).subset ?_
    intro x hx
    constructor
    · intro j
      change x₀ j - R ≤ x j
      have hv : |x j - x₀ j| ≤ R := short_bound P hT hx.2 j
      obtain ⟨hl,hu⟩ := abs_le.mp hv
      linarith
    · intro j
      change x j ≤ x₀ j + R
      have hv : |x j - x₀ j| ≤ R := short_bound P hT hx.2 j
      obtain ⟨hl,hu⟩ := abs_le.mp hv
      linarith
  obtain ⟨y, hy⟩ := attainable
  obtain ⟨z, hz, _, hs⟩ := compress P hT h₀ hy
  obtain ⟨x, hx, hm⟩ := Set.exists_min_image S (evaluate P.c) hfin ⟨z, hz, hs⟩
  refine ⟨x, ⟨hx.1, ?_⟩, hx.2, short_bound P hT hx.2⟩
  intro y hy
  obtain ⟨z, hz, hcost, hs⟩ := compress P hT h₀ hy
  exact (hm z ⟨hz, hs⟩).trans hcost

end
end GroupOptimization.GroupConstrainedIP.Decomposition
