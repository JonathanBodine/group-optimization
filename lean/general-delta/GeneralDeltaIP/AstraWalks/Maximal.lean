import GeneralDeltaIP.AstraWalks.Segments

/-! # A longest alternating trail in a connected balanced support -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {x y : State V} {S X : Finset I}

private theorem exists_exit (h : Segment f X x y) (sub : X ⊆ S) (sum : ∑ i ∈ S, (f i).val = 0)
    (ne : y ≠ x) : ∃ i ∈ S \ X, ∃ z, (f i).Goes y z := by
  have rest : (∑ i ∈ S \ X, (f i).val) = atom y - atom x := by
    have eq := sum_sdiff (f := fun i ↦ (f i).val) sub
    rw [sum,h.sum] at eq
    exact (eq_neg_of_add_eq_zero_left eq).trans (neg_sub ..)
  have pos : 0 < ∑ i ∈ S \ X, sgn y.2 * (f i).val y.1 := by
    have hv := congrFun rest y.1
    simp only [Finset.sum_apply,Pi.sub_apply] at hv
    rw [← mul_sum,hv]
    rcases x with ⟨u,b⟩
    rcases y with ⟨v,c⟩
    cases b <;> cases c <;> by_cases eq : v = u <;> simp_all [atom,sgn]
  have good : ∃ i ∈ S \ X, 0 < sgn y.2 * (f i).val y.1 := by
    by_contra! no
    exact pos.not_ge (sum_nonpos no)
  obtain ⟨i,hi,good⟩ := good
  refine ⟨i,hi,?_⟩
  rcases y with ⟨v,c⟩
  by_cases u : v = (f i).tail.1
  · have t := (f i).diff
    subst v
    refine ⟨(f i).head,.inl ⟨Prod.ext rfl ?_,rfl⟩⟩
    change c = _
    cases c <;> cases hb : (f i).tail.2 <;> simp [Dart.val,atom,t,hb,sgn] at good ⊢
  by_cases w : v = (f i).head.1
  · subst v
    refine ⟨mate (f i).tail,.inr ⟨Prod.ext rfl ?_,rfl⟩⟩
    change c = ! (f i).head.2
    cases c <;> cases hb : (f i).head.2 <;> simp [Dart.val,atom,u,hb,sgn] at good ⊢
  simp [Dart.val,atom,u,w] at good

theorem longest (h : Connected f S) (w : Word f S) : ∃ x, Segment f S x x := by
  let A := S.powerset.filter (fun X ↦ ∃ x y, Segment f X x y)
  obtain ⟨i,hi⟩ := w.1
  have first : {i} ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),
    _,_,Segment.single (.inl ⟨rfl,rfl⟩)⟩
  obtain ⟨X,hX,maximal⟩ := A.exists_max_image card ⟨_,first⟩
  obtain ⟨sub,x,y,p⟩ := mem_filter.mp hX
  rw [mem_powerset] at sub
  have stop {u v z : State V} (r : Segment f X u v) {j : I} (hj : j ∈ S \ X)
      (a : (f j).Goes v z) : False := by
    obtain ⟨inside,fresh⟩ := mem_sdiff.mp hj
    have k : X ∪ {j} ∈ A := mem_filter.mpr ⟨mem_powerset.mpr
      (union_subset sub (singleton_subset_iff.mpr inside)),_,_,r.trans (Segment.single a)
        (by simpa using fresh)⟩
    have := maximal _ k
    simp [card_insert_of_notMem fresh] at this
  have eq : y = x := by
    by_contra ne
    obtain ⟨j,hj,z,a⟩ := exists_exit p sub w.2 ne
    exact stop p hj a
  subst y
  by_cases done : X = S
  · exact ⟨x,done ▸ p⟩
  have ne : X.Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) (maximal _ first))
  obtain ⟨v,l,r⟩ := not_disjoint_iff.mp (h _ sub ne done)
  obtain ⟨j,hj,m⟩ := mem_biUnion.mp r
  rcases mem_insert.mp m with rfl|m
  · exact (stop (p.restart (y := (f j).tail) l) hj (.inl ⟨rfl,rfl⟩)).elim
  obtain rfl := mem_singleton.mp m
  exact (stop (p.restart (y := mate (f j).head) l) hj (.inr ⟨rfl,rfl⟩)).elim

end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
