import GeneralDeltaIP.AstraWalks.TrackFrame

/-! # Recovering the nonempty intervening parts of the cyclic tour -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


namespace Tour.Frame

variable {J : Type} {S : Finset I} {T : Tour f S} (D : Frame T J)

def lo (i : J) := low (D.track i)
def hi (i : J) := high (D.track i)

theorem mem (i : J) : D.lo i ∈ D.track i ∧ D.hi i ∈ D.track i := first_last (D.basic _).1

theorem lh (i : J) : D.lo i ≤ D.hi i := (sandwich (D.mem i).1).2

theorem lt (i : J) : D.hi i < S.card := mem_range.mp ((D.basic i).2.1 (D.mem i).2)

theorem distinct : Function.Injective D.lo := by
  intro i j e
  by_contra ne
  exact disjoint_left.mp (D.sep ne) (D.mem i).1 (e.symm ▸ (D.mem j).1)

theorem earlier {i j} (h : D.lo i < D.lo j) : D.hi i < D.lo j :=
  (D.basic i).2.2.order (D.basic j).2.2 (D.sep fun e ↦ h.ne (congrArg _ e))
    (D.mem i).1 (D.mem j).1 h _ (D.mem i).2 _ (D.mem j).1

def Follows (i j : J) :=
  (D.hi i < D.lo j ∧ ∀ k, D.lo i < D.lo k → D.lo j ≤ D.lo k) ∨
  ((∀ k, D.lo k ≤ D.lo i) ∧ ∀ k, D.lo j ≤ D.lo k)

theorem successors [Fintype J] : ∃ s : Equiv.Perm J, ∀ i, D.Follows i (s i) := by
  have ex (i : J) : ∃ j, D.Follows i j := by
    let A := univ.filter fun k ↦ D.lo i < D.lo k
    rcases A.eq_empty_or_nonempty with h|h
    · obtain ⟨j,_,least⟩ := univ.exists_min_image D.lo ⟨i,mem_univ _⟩
      refine ⟨j,.inr ⟨fun k ↦ le_of_not_gt fun e ↦ ?_,fun k ↦ least k (mem_univ _)⟩⟩
      have m : k ∈ A := mem_filter.mpr ⟨mem_univ _,e⟩
      simp [h] at m
    obtain ⟨j,u,v⟩ := A.exists_min_image D.lo h
    exact ⟨j,.inl ⟨D.earlier (mem_filter.mp u).2,fun k lt ↦ v k (mem_filter.mpr ⟨mem_univ _,lt⟩)⟩⟩
  choose s next using ex
  have lt {i j} (h : D.lo i < D.lo j) : s i ≠ s j := by
    intro eq
    have n := next i
    rw [eq] at n
    rcases n with ⟨u,v⟩|⟨last,_⟩
    · rcases next j with ⟨p,_⟩|⟨_,q⟩
      · exact p.not_ge ((v j h).trans (D.lh _))
      exact u.not_ge ((q i).trans (D.lh _))
    exact h.not_ge (last _)
  have inj : Function.Injective s := by
    intro i j eq
    exact D.distinct (le_antisymm (le_of_not_gt fun h ↦ lt h eq.symm)
      (le_of_not_gt fun h ↦ lt h eq))
  exact ⟨Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩,next⟩

def gap (i j : J) :=
  if D.hi i < D.lo j then T.slab (D.hi i) (D.lo j)
  else T.slab (D.hi i) S.card ∪ T.slab 0 (D.lo j)

variable {D} {i j k l : J}

theorem Follows.endpoints (_h : D.Follows i j) : (D.gap i j).Nonempty ∧
    (∑ e ∈ D.gap i j, (f e).val) = atom (T.x (D.hi i)) - atom (T.x (D.lo j)) := by
  unfold gap
  have bound := (D.lh j).trans (D.lt j).le
  split
  next u => exact ⟨T.slab_ne u,T.telescope u.le bound⟩
  next u =>
    refine ⟨(T.slab_ne (D.lt i)).mono subset_union_left,?_⟩
    rw [sum_union (T.slab_disjoint (le_of_not_gt u) le_rfl bound).symm,
      T.telescope (D.lt i).le le_rfl,T.telescope (Nat.zero_le _) bound,T.closed]
    abel

theorem Follows.avoid (h : D.Follows i j) (k : J) :
    Disjoint (D.gap i j) (T.slab (D.lo k) (D.hi k)) := by
  have high (m : ∀ k, D.lo k ≤ D.lo i) : D.hi k ≤ D.hi i := by
    rcases (m k).eq_or_lt with e|e
    · rw [D.distinct e]
    exact (D.earlier e).le.trans (D.lh _)
  have b := (D.lh _).trans (D.lt j).le
  unfold gap
  rcases h with ⟨u,v⟩|⟨m,n⟩
  · rw [ite_eq_left u]
    rcases lt_or_ge (D.lo i) (D.lo k) with p|p
    · exact T.slab_disjoint (v k p) (D.lt k).le b
    have t : D.hi k ≤ D.hi i := by
      rcases p.eq_or_lt with e|e
      · rw [D.distinct e]
      exact (D.earlier e).le.trans (D.lh _)
    exact (T.slab_disjoint t b (D.lt k).le).symm
  rw [ite_eq_right (((n i).trans (D.lh i)).not_gt)]
  exact disjoint_union_left.mpr ⟨(T.slab_disjoint (high m) le_rfl (D.lt k).le).symm,
    T.slab_disjoint (n k) (D.lt k).le b⟩

theorem Follows.disjoint (h : D.Follows i j) (g : D.Follows k l) (lt : D.lo i < D.lo k) :
    Disjoint (D.gap i j) (D.gap k l) := by
  rcases h with ⟨a,b⟩|⟨c,_⟩
  · rw [gap,ite_eq_left a,gap]
    have u := (b k lt).trans (D.lh _)
    have v := (D.lh j).trans (D.lt j).le
    have w := (D.lh l).trans (D.lt l).le
    split
    · exact T.slab_disjoint u w v
    next not_before =>
      obtain ⟨_,n⟩ := g.resolve_left (fun t ↦ not_before t.1)
      exact disjoint_union_right.mpr ⟨T.slab_disjoint u le_rfl v,
        (T.slab_disjoint ((n i).trans (D.lh i)) v w).symm⟩
  exact (lt.not_ge (c _)).elim

theorem run_covers (D : Frame T J) (i : J) :
    T.run (D.beginAt i) (D.endAt i) = T.slab (D.lo i) (D.hi i) := by
  have h : low (D.track i) ≤ high (D.track i) := D.lh i
  cases eq : D.read i <;> simp [beginAt,endAt,start,finish,eq,lo,hi,run,h]

end Tour.Frame
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
