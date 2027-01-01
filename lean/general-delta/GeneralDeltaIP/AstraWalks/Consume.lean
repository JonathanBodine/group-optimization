import GeneralDeltaIP.AstraWalks.Cursor

/-! # The removed region, its center and preservation of the suffix invariant -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

variable {k : ℕ}

namespace Portions

variable {P : Family n k C} {A : Config n k} {s : Fin k → ℚ}
    {i j l : Fin k} {v x y : Fin n} {t q : ℕ}

theorem in_remaining :
    v ∈ remaining P A ↔ v ∈ P.T ∧
      (∃ i, active P A i ∧ P.d (head P A i) v ≤ A.budget i) ∧
      ∀ i, v ∈ A.ban i → a C < P.d v (head P A i) := by
  simp [remaining,front,back]

theorem shrinks (g : Invariant P A) (h : Choice P A s j) :
    remaining P (update P A s j) ⊆ remaining P A := by
  intro v m
  obtain ⟨t,⟨i,a,b⟩,out⟩ := in_remaining.mp m
  obtain ⟨_,l,z⟩ := prices g s j i
  have r := P.upper z b
  refine in_remaining.mpr ⟨t,⟨i,(cur_mono ..).trans a,?_⟩,fun e u ↦ ?_⟩
  · have k : rho P (head P A i) v ≤ A.budget i := by
      rw [changed a] at r
      linarith [P.triangle (head P A i) (head P (update P A s j) i) v]
    exact (P.lower (k.trans_lt (by linarith [(g.budgets i).2.1,P.small.2]))).trans k
  by_cases p : e ∈ picked P A s j
  · by_contra! k
    have x := P.upper P.grid_a k
    linarith [P.triangle (head P (update P A s j) i) v (head P A e),h.far (outside a) p,P.small.1]
  rw [← retained_head p]
  exact out _ (by simpa [update,p] using u)

theorem emitted (v : Fin n) (m : v ∈ piece P A s j) :
    v ∈ remaining P A \ remaining P (update P A s j) := by
  obtain ⟨a,b⟩ := mem_inter.mp m
  obtain ⟨z,_,i,p,k⟩ := mem_filter.mp b
  refine mem_sdiff.mpr ⟨a,fun t ↦ ?_⟩
  have u := (in_remaining.mp t).2.2 i (by simpa [update,p] using z)
  rw [updated_head p] at u
  exact u.not_ge (back_mem.mp k)

theorem near_later {t' : ℕ} (t : q ≤ P.last i) (u : t' ≤ q) :
    P.d (P.x i t') (P.x i q) ≤ a C := by
  have z := P.along u t
  have b : 0 ≤ P.psi i q := P.nonneg _ _ t
  have d : P.psi i t' ≤ P.psi i 0 :=
    sub_nonneg.mp ((P.nonnegative ..).trans (P.along (i := i) (Nat.zero_le t') (u.trans t)))
  exact (P.lower (z.trans_lt (by linarith [P.short i,P.small.2]))).trans (by linarith [P.short i])

theorem take_all (g : Invariant P A) (h : Choice P A s j)
    (m : consumed P A s j v) : v ∈ piece P A s j := by
  obtain ⟨i,u,t,p,b,rfl⟩ := m
  refine mem_inter.mpr ⟨(g.suffix i t p.2).mpr p.1,mem_filter.mpr
    ⟨(before_stop h p).mp b,⟨i,u,front_mem.mpr ?_⟩,i,u,back_mem.mpr ?_⟩⟩
  · rw [current_head (in_picked.mp u).1]
    exact near_later p.2 p.1
  exact near_later (min_le_right ..) (le_min b.le p.2)

theorem principal (h : Choice P A s j) : consumed P A s j (head P A j) := by
  have p : position P A j (A.cur j) := ⟨le_rfl,h.current⟩
  exact ⟨j,h.main,_,p,(before_stop h p).mpr (by rw [← current_head h.current]; exact (in_picked.mp h.main).2),
    (current_head h.current).symm⟩

theorem centered (h : Choice P A s j) (m : v ∈ piece P A s j) :
    P.d v (head P A j) ≤ 1/4 ∧ P.d (head P A j) v ≤ 1/4 := by
  obtain ⟨z,⟨i,u,p⟩,_⟩ := mem_filter.mp (mem_inter.mp m).2
  have x := (ball_mem.mp (h.sub z)).trans (h.good _ h.current).hi
  have y := (h.close u).1
  constructor
  · exact (P.lower (x.trans_lt (by norm_num))).trans (by linarith)
  have b := (P.lower (y.trans_lt (by norm_num))).trans y
  linarith [P.tri (head P A j) (head P A i) v,front_mem.mp p,P.small.2]

theorem keep (g : Invariant P A) (h : Choice P A s j)
    (p : position P A i t) (u : P.x i t ∉ region P A s j) :
    P.x i t ∈ remaining P (update P A s j) := by
  have a : (update P A s j).cur i ≤ t := by
    simp only [update]
    split
    · exact le_of_not_gt fun b ↦ u ((before_stop h p).mp b)
    exact p.1
  have b : active P (update P A s j) i := a.trans p.2
  have m := (g.suffix i t p.2).mpr p.1
  refine in_remaining.mpr ⟨P.mem _ _ p.2,⟨i,b,?_⟩,fun l d ↦ ?_⟩
  · have z := P.along a p.2
    rw [current_head b]
    have r := enough g b
    have l := P.nonneg _ _ p.2
    exact (P.lower (z.trans_lt (by linarith [(prices g s j i).2.1,P.small.2]))).trans (by linarith)
  by_cases e : l ∈ picked P A s j
  · exact (u (by simpa [update,e] using d)).elim
  rw [retained_head e]
  exact (in_remaining.mp m).2.2 l (by simpa [update,e] using d)

theorem preserved (g : Invariant P A) (h : Choice P A s j) : Invariant P (update P A s j) := by
  refine ⟨fun i ↦ ?_,prices g s j,fun _ ↦ enough g,fun i ↦ ?_,fun i t m ↦ ?_⟩
  · simp only [update]
    split
    next u => exact (stop_info u).2.1
    exact g.index i
  · simp only [update]
    split
    · exact region_valid h
    exact g.bans _
  constructor
  · intro u
    have a := (g.suffix i t m).mp (shrinks g h u)
    simp only [update]
    split
    next b =>
      exact le_of_not_gt fun l ↦ (mem_sdiff.mp (emitted _
        (take_all g h ⟨i,b,t,⟨a,m⟩,l,rfl⟩))).2 u
    exact a
  intro a
  have p : position P A i t := ⟨(cur_mono ..).trans a,m⟩
  refine keep g h p fun l ↦ ?_
  have z := (h.initial p l).1
  rw [show (update P A s j).cur i = stop P A s j i by simp [update,z]] at a
  exact (not_lt_of_ge a) ((before_stop h p).mpr l)

theorem oneStep : OneStep := by
  intro n k C P A s j g h
  have sub := shrinks g h
  refine ⟨⟨sub,fun v ↦ emitted v,?_⟩,
    ⟨fun _ ↦ take_all g h,take_all g h (principal h),fun _ ↦ centered h⟩,
    ?_,⟨Finset.sdiff_sdiff_eq_self sub,preserved g h⟩⟩
  · ext x
    exact ⟨fun m ↦ mem_inter.mpr ⟨emitted _ m,(mem_inter.mp m).2⟩,
      fun m ↦ mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp m).1).1,(mem_inter.mp m).2⟩⟩
  rintro _ ⟨i,t,u,rfl⟩ m z
  have p : position P A i t := ⟨(g.suffix i t u).mp m,u⟩
  exact keep g h p fun l ↦ z ⟨i,(h.initial p l).1,t,p,(before_stop h p).mpr l,rfl⟩

end Portions
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
