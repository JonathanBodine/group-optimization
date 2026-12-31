import GeneralDeltaChallenges.ForestPaths

/-! # Grouping edges by their proper terminal ancestors -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift.RegionProof

variable {V : Type} {T : Tree V} {H : Finset V} {x y i j z : V}

def pool (T : Tree V) (H : Finset V) (i : V) :=
  {j ∈ T.P i | ∀ z ∈ H, z ∈ T.P i → z ≠ i → j ∉ T.P z}

def Least (T : Tree V) (H : Finset V) (f : V → V) :=
  ∀ i, i ∈ T.P i → f i ∈ pool T H i ∧ ∀ j ∈ pool T H i, T.ht (f i) ≤ T.ht j

theorem pick [Fintype V] (T : Tree V) (H : Finset V) : ∃ f, Least T H f := by
  classical
  have each (i : V) : ∃ u, i ∈ T.P i →
      u ∈ pool T H i ∧ ∀ j ∈ pool T H i, T.ht u ≤ T.ht j := by
    by_cases active : i ∈ T.P i
    · have self : i ∈ pool T H i := by
        refine ⟨active,fun z _ zi ne iz ↦ ?_⟩
        exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
      obtain ⟨u,hu⟩ := Set.exists_min_image _ T.ht (pool T H i).toFinite ⟨i,self⟩
      exact ⟨u,fun _ ↦ hu⟩
    exact ⟨i,fun h ↦ (active h).elim⟩
  choose f hf using each
  exact ⟨f,hf⟩

theorem agree {f : V → V} (least : Least T H f)
    (actI : i ∈ T.P i) (actJ : j ∈ T.P j)
    (eq : ∀ z ∈ H, (z ∈ T.P i ∧ z ≠ i) ↔ (z ∈ T.P j ∧ z ≠ j))
    (meet : (pool T H i ∩ pool T H j).Nonempty) : f i = f j := by
  obtain ⟨w,iw,jw⟩ := meet
  obtain ⟨fi,mini⟩ := least i actI
  obtain ⟨fj,minj⟩ := least j actJ
  have li := T.chain fi.1 iw.1 (mini _ iw)
  have lj := T.chain fj.1 jw.1 (minj _ jw)
  have le := mini (f j) ⟨T.nested iw.1 lj,fun z hz zi ne ↦
    let h := (eq z hz).mp ⟨zi,ne⟩
    fj.2 z hz h.1 h.2⟩
  have ge := minj (f i) ⟨T.nested jw.1 li,fun z hz zj ne ↦
    let h := (eq z hz).mpr ⟨zj,ne⟩
    fi.2 z hz h.1 h.2⟩
  by_contra ne
  exact (T.depth (T.chain li lj le) ne).not_ge ge

theorem junction (hi : i ∈ T.arm x y) : T.P x ∩ T.P y ⊆ T.P i := by
  rintro t ⟨tx,ty⟩
  rcases le_total (T.ht t) (T.ht i) with h|h
  · exact T.chain tx hi.1 h
  exact (hi.2 (T.nested ty (T.chain hi.1 tx h))).elim

def Clear (T : Tree V) (H : Finset V) (x y : V) :=
  ∀ z ∈ H, T.P x ∩ T.P y ⊆ T.P z → T.P z ⊆ T.P x ∪ T.P y →
    T.P z = T.P x ∨ T.P z = T.P y

theorem Clear.flip (h : Clear T H x y) : Clear T H y x := by
  intro z hz sub sup
  rw [Set.inter_comm] at sub
  rw [Set.union_comm] at sup
  exact (h z hz sub sup).symm

theorem profile (clear : Clear T H x y) (hi : i ∈ T.arm x y) (z : V) (hz : z ∈ H) :
    (z ∈ T.P i ∧ z ≠ i) ↔ z ∈ T.P x ∩ T.P y := by
  constructor
  · rintro ⟨zi,ne⟩
    have zx := T.nested hi.1 zi
    refine ⟨zx,?_⟩
    by_contra zy
    rcases clear z hz (junction ⟨zx,zy⟩) ((T.nested zx).trans Set.subset_union_left) with eq|eq
    · have iz : i ∈ T.P z := eq.symm ▸ hi.1
      exact (T.depth zi ne).not_ge (T.depth iz ne.symm).le
    exact zy (eq ▸ T.active zx)
  exact fun h ↦ ⟨junction hi h,fun eq ↦ hi.2 (eq ▸ h.2)⟩

theorem same_arm_of {f : V → V} (least : Least T H f)
    (prof : ∀ {u}, u ∈ T.arm x y → ∀ z ∈ H,
      (z ∈ T.P u ∧ z ≠ u) ↔ z ∈ T.P x ∩ T.P y)
    (hi : i ∈ T.arm x y) (hj : j ∈ T.arm x y) : f i = f j := by
  apply agree least (T.active hi.1) (T.active hj.1)
    (fun z hz ↦ (prof hi z hz).trans (prof hj z hz).symm)
  have ok {u v} (hu : u ∈ T.arm x y) (hv : v ∈ T.arm x y) (uv : u ∈ T.P v) :
      u ∈ pool T H v := by
    refine ⟨uv,fun z hz zv ne uz ↦ hu.2 ?_⟩
    exact T.nested ((prof hv z hz).mp ⟨zv,ne⟩).2 uz
  rcases le_total (T.ht i) (T.ht j) with h|h
  · exact ⟨i,ok hi hi (T.active hi.1),ok hi hj (T.chain hi.1 hj.1 h)⟩
  exact ⟨j,ok hj hi (T.chain hj.1 hi.1 h),ok hj hj (T.active hj.1)⟩

theorem across [Fintype V] {f : V → V} (least : Least T H f) (root : ∃ z ∈ H, T.P z = ∅)
    (clear : Clear T H x y) (hi : i ∈ T.arm x y) (hj : j ∈ T.arm y x) : f i = f j := by
  have absent (z) (hz : z ∈ H) (eq : T.P z = T.P x ∩ T.P y) : False := by
    rcases clear z hz eq.ge
      (eq.le.trans (Set.inter_subset_left.trans Set.subset_union_left)) with left|right
    · exact hi.2 ((left.symm.trans eq).le hi.1).2
    exact hj.2 ((right.symm.trans eq).le hj.1).1
  have live : (T.P x ∩ T.P y).Nonempty := by
    obtain ⟨z,hz,empty⟩ := root
    by_contra no
    exact absent z hz (empty.trans (Set.not_nonempty_iff_eq_empty.mp no).symm)
  obtain ⟨w,hw,top⟩ := Set.exists_max_image _ T.ht (Set.toFinite _) live
  have prof (z) (hz : z ∈ H) :
      (z ∈ T.P j ∧ z ≠ j) ↔ z ∈ T.P x ∩ T.P y := by
    rw [Set.inter_comm]
    exact profile clear.flip hj z hz
  have no (z) (hz : z ∈ H) (hz' : z ∈ T.P x ∩ T.P y) : w ∉ T.P z := by
    intro wz
    apply absent z hz
    refine Set.Subset.antisymm (Set.subset_inter (T.nested hz'.1) (T.nested hz'.2)) ?_
    exact fun t ht ↦ T.nested wz (T.chain ht.1 hw.1 (top t ht))
  exact agree least (T.active hi.1) (T.active hj.1)
    (fun z hz ↦ (profile clear hi z hz).trans (prof z hz).symm)
    ⟨w,⟨junction hi hw,fun z hz zi ne ↦ no z hz ((profile clear hi z hz).mp ⟨zi,ne⟩)⟩,
      junction hj ⟨hw.2,hw.1⟩,fun z hz zj ne ↦ no z hz ((prof z hz).mp ⟨zj,ne⟩)⟩

theorem same [Fintype V] {f : V → V} (least : Least T H f) (root : ∃ z ∈ H, T.P z = ∅)
    (clear : Clear T H x y) : T.same f x y := by
  rintro i (hi|hi) j (hj|hj)
  · exact same_arm_of least (profile clear) hi hj
  · exact across least root clear hi hj
  · exact across least root clear.flip hi hj
  exact same_arm_of least (profile clear.flip) hi hj

end GroupOptimization.GeneralDeltaIP.ForestLift.RegionProof
