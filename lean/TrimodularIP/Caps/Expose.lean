import TrimodularIP.Caps.Tie

/-! # Joint columns above a tied edge (Claims 7.B and 7.F) -/

set_option autoImplicit false
noncomputable section

namespace GroupOptimization.TrimodularIP.Caps

open Circuits Representatives Sites Sites.Projection Linkage Matrix Finset Function
open scoped Classical

variable {ι κ τ : Type} [Fintype ι] {n : ℕ} {D : Matrix ι (Fin n) ℤ}
  {F : Matrix κ (Fin n) ℝ} {γ : Fin n → ℤ} {I J S T : Finset ι}
  {u : τ → Fin n → ℝ} {x y z d : Fin n → ℝ}


variable {i j k : ι} {c : Form n} {p : τ → ι}

/-- We can pivot on any unit change of d. This can subtract d from some
lifts, which preserves all minors using d as the last column. -/
theorem pivotEdge (h : LocalData D F γ I) (hu : LiftFamily D I p u)
    (he : Edge D p u d) (hj : position D j d = 1) :
    Joint D (attachDir d (fun t ↦ u t - position D j (u t) • d)) := by
  apply he.append j (.inl rfl) hj
  · intro t
    simp [hj]
  intro t
  rcases hu.binary h t j with h|h <;> simp [h]

omit [Fintype ι] in
theorem optMiddle (ho : Optimal D I c x) (hd : d ∈ kernel D I) (hc : c d = 0) :
    Optimal D I c (x + (1/2 : ℝ) • d) := by
  intro y hy he
  have hs := (kernel D I).add_mem he ((kernel D I).smul_mem (1/2 : ℝ) hd)
  rw [sub_add_eq_sub_sub,sub_add_cancel] at hs
  simpa [hc] using ho y hy hs

variable [Fintype τ]

theorem tiedLine (h : LocalData D F γ I) (hi : i ∈ I)
    (hx : 0 ≤ realMat D *ᵥ x) (hx' : 0 ≤ realMat D *ᵥ (x + d))
    (hd : d ∈ kernel D I) (he : Incident D i x d)
    (hu : LiftFamily D I p u) (hc : c d = 0)
    (hg : RelativeGeneric D {k | position D k x = 0 ∧ position D k d = 0} c)
    (ho : Optimal D I c (x + ∑ t, u t)) : Edge D p u d := by
  let A := (I : Set ι) ∪ {k | CommonZero D u k ∧ position D k d = 0}
  let w := x + (∑ t, u t) + (1/2 : ℝ) • d
  have mid (k) : position D k w =
      (position D k x + position D k (x+d)) / 2 + position D k (∑ t, u t) := by
    simp [w]; ring
  have hx1 (k) : 0 ≤ position D k x := hx k
  have hx2 (k) : 0 ≤ position D k (x+d) := hx' k
  have hu' (k) : 0 ≤ position D k (∑ t, u t) := hu.sum_nonneg h _ k
  have hw : 0 ≤ realMat D *ᵥ w := by
    intro k
    change 0 ≤ position D k w
    rw [mid]
    exact add_nonneg (div_nonneg (add_nonneg (hx1 _) (hx2 _)) (by norm_num)) (hu' k)
  have le (z) (hz : Fixed D A z) : 0 ≤ c z := by
    refine (optMiddle ho hd hc).tangent hw (mem_kernel.mpr fun k hk ↦ hz _ (.inl hk))
      (fun k hk ↦ (hz k (.inr ⟨?_,?_⟩)).ge)
    · intro t
      rw [mid] at hk
      exact hu.zero_sum h (K := univ) (by linarith [hx1 k,hx2 k,hu' k]) (mem_univ t)
    rw [mid] at hk
    have he' := hx2 k
    rw [map_add] at hk he'
    linarith [hx1 k,hu' k]
  have annihilates (z) (hz : Fixed D A z) : c z = 0 := by
    have hn : Fixed D A (-z) := fun k hk ↦ by simp [hz k hk]
    exact le_antisymm (by simpa using le (-z) hn) (le z hz)
  refine ⟨hu.unit h,fun t ↦ mem_kernel.mp hd _ (hu.inside t),fun y hy hz ↦ ?_⟩
  have ha : Fixed D A y := by
    rintro k (hk|⟨hk,hd'⟩)
    · by_cases hmem : k ∈ Set.range p
      · obtain ⟨t,rfl⟩ := hmem
        exact hy t
      exact hz k (fun t ↦ (hu.site h hk t).trans (ite_eq_right (fun e ↦ hmem ⟨_,e.symm⟩)))
        (mem_kernel.mp hd k hk)
    exact hz k hk hd'
  exact he.line y (ha _ (.inl hi)) fun k hk hd' ↦ hg A annihilates y ha k ⟨hk,hd'⟩

theorem exposeEdge (h : LocalData D F γ I) (hi : i ∈ I) (hx : x ∈ Lifts D I i)
    (hx' : 0 ≤ realMat D *ᵥ (x + d)) (hd : d ∈ kernel D I) (he : Incident D i x d)
    (hf : Free D I c) (hc : c d = 0) (hlo : Lower D I c i (c x))
    (hp : ∀ t, p t ∈ I) (hp' : Injective p) (hne : ∀ t, i ≠ p t)
    (hn : NoMulti D I (insert i (univ.image p))) :
    ∃ u, Selected D I p u c ∧ Edge D p u d := by
  let Z := {k | position D k x = 0 ∧ position D k d = 0}
  obtain ⟨g,hg,hz,hr,hf',hmin⟩ := refineLifts h hf Z
  obtain ⟨u,hu,hg',hu'⟩ := selectLifts h hp hp' hf'
  have hxe : g x = c x := hz x (fun _ hk ↦ hk.1)
  have hde : g d = 0 := (hz d fun _ hk ↦ hk.2).trans hc
  let q : Option τ → ι := fun t ↦ t.elim i p
  have hs : Selected D I q (attachDir x u) g := by
    refine ⟨⟨?_,?_,?_⟩,hf',?_⟩
    · rintro (_|t)
      · exact hi
      · exact hp t
    · rintro (_|s) (_|t) hst
      · rfl
      · exact (hne t hst).elim
      · exact (hne s hst.symm).elim
      exact congrArg some (hp' hst)
    · rintro (_|t)
      · exact hx
      · exact hu.lifts t
    rintro (_|t)
    · intro y hy
      exact hxe.le.trans ((hlo y hy).trans (hg y hy.1))
    exact hu' t
  have hm : univ.image q = insert i (univ.image p) := by
    ext a
    simp [q,Option.exists,eq_comm]
  have ho := hs.optimal h (K := univ) (hm.symm ▸ hn)
  rw [Fintype.sum_option] at ho
  refine ⟨u,⟨hu,hf,fun t ↦ hmin _ (hp t) _ (hu.lifts t) (hu' t)⟩,
    tiedLine h hi ?_ hx' hd he hu hde hr ho⟩
  obtain ⟨r,hray,rfl⟩ := hx
  exact hray.1.nonneg

end GroupOptimization.TrimodularIP.Caps
