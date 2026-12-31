import GeneralDeltaChallenges.Rural
import GeneralDeltaIP.WallGraphTravel.Results
import GeneralDeltaIP.WallGraphSector.Results

/-! # The order of unavoidable vertices on a simple path -/

namespace GroupOptimization.GeneralDeltaIP.Rural

open WallGraph Torso

variable {E V : Type} {a b : E → V} {H : Set E} {A U : Set V} {s t : V}
    {n : ℕ} {p : Fin (n+1) → V}

private theorem must_visit (route : Joins a b H U s t) (sub : U ⊆ A) :
    necessary a b H A s t ⊆ U := by
  obtain ⟨S,inside,tied,start,stop⟩ := route
  intro x hx
  by_contra miss
  refine hx.2 ⟨S,?_,tied,start,stop⟩
  intro y hy
  exact ⟨sub (inside hy),fun eq ↦ miss ((show y = x from eq) ▸ inside hy)⟩

private theorem path_between (joins : Joins a b H A s t) :
    ∃ n, ∃ p : Fin (n+1) → V, Walk a b H p ∧ p 0 = s ∧ p (Fin.last n) = t ∧
      Set.range p ⊆ A ∧ necessary a b H A s t ⊆ Set.range p := by
  obtain ⟨S,sub,tied,start,stop⟩ := joins
  obtain ⟨n,p,walk,hs,ht,inside⟩ := travel a b H S tied s start t stop
  refine ⟨n,p,walk,hs,ht,inside.trans sub,must_visit ?_ (inside.trans sub)⟩
  exact ⟨_,Set.image_subset_range _ _,traceWalk a b H n p walk 0 (Fin.last n) (Fin.zero_le _),
    ⟨0,⟨le_rfl,Fin.zero_le _⟩,hs⟩,⟨_,⟨Fin.zero_le _,le_rfl⟩,ht⟩⟩

/-- Any connected shortcut must still contain the unavoidable intermediate vertices. -/
private theorem shortcut (walk : Walk a b H p) (hs : p 0 = s) (ht : p (Fin.last n) = t)
    (inside : Set.range p ⊆ A) (sub : U ⊆ A) (tied : Tied a b H U)
    {i j k : Fin (n+1)} (hi : p i ∈ U) (hj : p j ∈ U) (left : i < k) (right : k < j)
    (hk : p k ∈ necessary a b H A s t) : p k ∈ U := by
  let L := p '' Set.Icc 0 i
  let R := p '' Set.Icc j (Fin.last n)
  have ltied : Tied a b H L := traceWalk a b H n p walk 0 i (Fin.zero_le _)
  have rtied : Tied a b H R := traceWalk a b H n p walk j (Fin.last n) (Fin.le_last _)
  have all := (ltied.merge tied ⟨p i,⟨i,⟨Fin.zero_le _,le_rfl⟩,rfl⟩,hi⟩).merge rtied
    ⟨p j,Or.inr hj,⟨j,⟨le_rfl,Fin.le_last _⟩,rfl⟩⟩
  have route : Joins a b H (L ∪ U ∪ R) s t :=
    ⟨_,Set.Subset.rfl,all,Or.inl (Or.inl ⟨0,⟨le_rfl,Fin.zero_le _⟩,hs⟩),
      Or.inr ⟨Fin.last n,⟨Fin.le_last _,le_rfl⟩,ht⟩⟩
  have inc : L ∪ U ∪ R ⊆ A := Set.union_subset
    (Set.union_subset ((Set.image_subset_range _ _).trans inside) sub)
    ((Set.image_subset_range _ _).trans inside)
  rcases must_visit route inc hk with (⟨l,hl,eq⟩ | mem) | ⟨l,hl,eq⟩
  · exact (left.not_ge (walk.1 eq ▸ hl.2)).elim
  · exact mem
  exact (right.not_ge (walk.1 eq ▸ hl.1)).elim

theorem two : Two := by
  intro E V _ a b H A s t joins T sub tied
  obtain ⟨n,p,walk,hs,ht,inside,visit⟩ := path_between joins
  let B := fringe a b H (necessary a b H A s t) T
  let I := p ⁻¹' B
  by_cases live : I.Nonempty
  · obtain ⟨i,hi,least⟩ := Set.exists_min_image I id I.toFinite live
    obtain ⟨j,hj,most⟩ := Set.exists_max_image I id I.toFinite live
    obtain ⟨_,u,hu,left⟩ := (show p i ∈ B from hi)
    obtain ⟨_,v,hv,right⟩ := (show p j ∈ B from hj)
    let U := insert (p j) (insert (p i) T)
    have conn : Tied a b H U := (tied.adjoin hu left).adjoin (Or.inr hv) right
    have inc : U ⊆ A := Set.insert_subset (inside ⟨j,rfl⟩)
      (Set.insert_subset (inside ⟨i,rfl⟩) (sub.trans Set.sdiff_subset))
    have bound : B ⊆ {p j,p i} := by
      intro x hx
      obtain ⟨k,rfl⟩ := visit hx.1
      by_cases eq : k = j
      · exact Or.inl (congrArg p eq)
      by_cases same : i = k
      · exact Or.inr (congrArg p same.symm)
      have meet := shortcut walk hs ht inside inc conn (Or.inr (Or.inl rfl)) (Or.inl rfl)
        (lt_of_le_of_ne (least k hx) same) (lt_of_le_of_ne (most k hx) eq) hx.1
      rcases meet with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      exact ((sub h).2 hx.1).elim
    refine (Set.ncard_le_ncard bound).trans ?_
    by_cases eq : p j = p i
    · simp [eq]
    exact (Set.ncard_pair eq).le
  have empty : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ by
    obtain ⟨k,rfl⟩ := visit hx.1
    exact live ⟨k,hx⟩
  change B.ncard ≤ 2
  simp [empty]

theorem straight : Straight := by
  intro E V a b H A s t diff joins all
  obtain ⟨n,p,walk,hs,ht,inside,visit⟩ := path_between joins
  cases n with
  | zero => exact (diff (hs.symm.trans ht)).elim
  | succ n =>
    refine ⟨n,p,⟨walk,?_⟩,hs,ht,Set.Subset.antisymm inside (all.trans visit)⟩
    intro i j lt edge
    by_contra ne
    let k : Fin (n+2) := ⟨i.val+1,by omega⟩
    have left : i < k := Nat.lt_succ_self i.val
    have right : k < j := by change i.val+1 < j.val; omega
    have one : Tied a b H {p i} := by rintro _ _ _ rfl _ rfl; rfl
    have inc : ({p j,p i} : Set V) ⊆ A := Set.insert_subset (inside ⟨j,rfl⟩)
      (Set.singleton_subset_iff.mpr (inside ⟨i,rfl⟩))
    have hit := shortcut walk hs ht inside inc (one.adjoin (Set.mem_singleton _) edge)
      (Or.inr rfl) (Or.inl rfl) left right (all (inside ⟨k,rfl⟩))
    exact hit.elim (fun h ↦ right.ne (walk.1 h)) (fun h ↦ left.ne' (walk.1 h))

end GroupOptimization.GeneralDeltaIP.Rural
