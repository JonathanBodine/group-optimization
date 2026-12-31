import GeneralDeltaChallenges.Fences

/-! # Numbering the layers between consecutive fences -/

namespace GroupOptimization.GeneralDeltaIP.Fences

open WallGraph Terrace

theorem number : Number := by
  classical
  intro V D l next
  let out (v : V) (i : ℕ) := i = 0 ∨ v ∉ D i
  let f (v : V) := Nat.findGreatest (out v) l
  have bound (v) : f v ≤ l := Nat.findGreatest_le _
  refine ⟨f,bound,?_⟩
  intro i pos le v
  constructor
  · intro lt
    by_contra off
    exact lt.not_ge (Nat.le_findGreatest le (show out v i from Or.inr off))
  intro hit
  by_contra! ge
  have large : out v (f v) :=
    Nat.findGreatest_spec (Nat.zero_le l) (show out v 0 from Or.inl rfl)
  apply large.resolve_left (pos.trans_le ge).ne'
  have grow (j : ℕ) (ij : i ≤ j) (jl : j ≤ l) : v ∈ D j := by
    induction j, ij using Nat.le_induction with
    | base => exact hit
    | succ j hj ih => exact next j (pos.trans_le hj) jl (ih (by omega))
  exact grow _ ge (bound v)

theorem assign_of : Banks → Difference → Assign := by
  intro banks diff E V a b H U X Y R l chain pos inside
  let D := bank a b H U X R
  have step (i) (hi : 0 < i) (il : i < l) : D i ∪ R i ⊆ D (i+1) :=
    (banks chain i hi il.le).2.2.2.2 il
  obtain ⟨f,bound,mem⟩ := number D l (fun i hi il ↦ Set.subset_union_left.trans (step i hi il))
  have rise (x y : V) (hy : y ∈ U) (adj : Adj a b H x y) : f y ≤ f x + 1 := by
    by_cases lt : f x + 1 < l
    · have hx := (mem (f x+1) (by omega) lt.le x).mp (by omega)
      have move := (banks chain _ (by omega : 0 < f x+1) lt.le).2.2.2.1 x hx y hy adj
      exact Nat.le_of_lt_succ ((mem _ (by omega) lt y).mpr (step _ (by omega) lt move))
    exact (bound y).trans (le_of_not_gt lt)
  have live (e) (he : e ∈ H) : a e ∈ U ∧ b e ∈ U :=
    ⟨inside (.inl ⟨e,he,rfl⟩),inside (.inr ⟨e,he,rfl⟩)⟩
  obtain ⟨_,within,dis,move,_⟩ := banks chain l pos le_rfl
  have full (x) (off : x ∉ D l) : f x = l :=
    le_antisymm (bound x) (le_of_not_gt (fun lt ↦ off ((mem l pos le_rfl x).mp lt)))
  refine ⟨f,⟨live,?_⟩,?_,?_,?_,?_,?_⟩
  · intro e he
    exact ⟨rise _ _ (live e he).1 ⟨e,he,.inr ⟨rfl,rfl⟩⟩,
      rise _ _ (live e he).2 ⟨e,he,.inl ⟨rfl,rfl⟩⟩⟩
  · intro i hi il
    have eq : slice U f i = D (i+1) \ D i := by
      ext x
      constructor
      · rintro ⟨_,eq⟩
        exact ⟨(mem (i+1) (by omega) il x).mp (by omega),
          fun h ↦ (show ¬ f x < i by omega) ((mem i hi il.le x).mpr h)⟩
      rintro ⟨hx,off⟩
      have low := (mem (i+1) (by omega) il x).mpr hx
      have high := mt (mem i hi il.le x).mp off
      exact ⟨((banks chain (i+1) (by omega) il).2.1 hx).1,by omega⟩
    rw [eq]
    exact diff chain i hi il
  · intro v hv
    have lt := (mem 1 (by omega) pos v).mpr ((banks chain 1 (by omega) pos).1 (.inl hv))
    omega
  · exact fun v hv ↦ full v (Set.disjoint_right.mp dis (.inl hv))
  · exact fun v hv ↦ full v (fun h ↦ hv (within h).1)
  rintro v hv w ⟨e,he,join⟩
  apply full
  intro hw
  rcases move w hw v (chain.high hv) ⟨e,he,Or.symm join⟩ with low | hit
  · exact Set.disjoint_left.mp dis low (.inl hv)
  exact Set.disjoint_left.mp (chain.right l pos le_rfl) (.inl hv) hit

end GroupOptimization.GeneralDeltaIP.Fences
