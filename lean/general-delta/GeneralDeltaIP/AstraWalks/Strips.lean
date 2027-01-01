import GeneralDeltaChallenges.AstraWalksWitnesses
import GeneralDeltaIP.AstraWalks.Positions

/-! # Disjoint intervals and the words they carry -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
open GeneralDeltaIP.Flow Finset
open scoped Classical

variable {V I U E : Type} {f : I → Dart V} {g : E → Dart U} {a b q : ℕ}


variable {A B X Y : Finset ℕ} {i j k l : ℕ}

theorem Before.disjoint (h : Before X Y) : Disjoint X Y :=
  disjoint_left.mpr fun _ x y ↦ lt_irrefl _ (h _ x _ y)

theorem Interval.order (a : Interval A) (b : Interval B) (d : Disjoint A B)
    (hi : i ∈ A) (hj : j ∈ B) (lt : i < j) : Before A B := by
  intro k hk l hl
  have kj : k < j := lt_of_not_ge fun h ↦
    disjoint_left.mp d (a i hi k hk j lt.le h) hj
  exact lt_of_not_ge fun h ↦ disjoint_left.mp d hk (b l hl j hj k h kj.le)

theorem interval_Icc (i j : ℕ) : Interval (Icc i j) := by
  intro u hu v hv w uw wv
  exact mem_Icc.mpr ⟨(mem_Icc.mp hu).1.trans uw,wv.trans (mem_Icc.mp hv).2⟩

theorem Interval.encloses (a : Interval A) (hi : i ∈ A) (hj : j ∈ A) : Icc i j ⊆ A :=
  fun k hk ↦ a i hi j hj k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2

namespace Tour

variable {S : Finset I} {T : Tour f S}

theorem inner_subset (T : Tour f S) (sub : X ⊆ Y) : T.innerEdges X ⊆ T.innerEdges Y := by
  intro e he
  obtain ⟨i,h,rfl⟩ := mem_image.mp he
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨sub (mem_filter.mp h).1,sub (mem_filter.mp h).2⟩,rfl⟩

theorem inner_disjoint (T : Tour f S) (x : X ⊆ range S.card) (y : Y ⊆ range S.card)
    (d : Disjoint X Y) : Disjoint (T.innerEdges X) (T.innerEdges Y) := by
  refine disjoint_left.mpr fun e u v ↦ ?_
  obtain ⟨i,h,rfl⟩ := mem_image.mp u
  obtain ⟨j,g,eq⟩ := mem_image.mp v
  have hi := (mem_filter.mp h).1
  have hj := (mem_filter.mp g).1
  exact disjoint_left.mp d hi ((T.inj (mem_range.mp (y hj)) (mem_range.mp (x hi)) eq) ▸ hj)

theorem inner_vertex {W : Finset I} (x : X ⊆ range S.card) (sub : W ⊆ T.innerEdges X)
    {v : V} (hv : v ∈ vertices f W) : ∃ i ∈ X, (T.x i).1 = v := by
  obtain ⟨e,he,m⟩ := mem_biUnion.mp hv
  obtain ⟨i,h,rfl⟩ := mem_image.mp (sub he)
  obtain ⟨a,b⟩ := mem_filter.mp h
  have choice : v = (T.x i).1 ∨ v = (T.x (i+1)).1 := by
    simp only [mem_insert,mem_singleton] at m
    rcases tips (T.arc i (mem_range.mp (x a))) with ⟨u,t⟩|⟨u,t⟩ <;> grind
  exact choice.elim (fun eq ↦ ⟨i,a,eq.symm⟩) (fun eq ↦ ⟨i+1,b,eq.symm⟩)

theorem slab_le (T : Tour f S) (h : Icc i j ⊆ X) : T.slab i j ⊆ T.innerEdges X := by
  intro e m
  obtain ⟨k,hk,rfl⟩ := mem_image.mp m
  obtain ⟨u,t⟩ := mem_Ico.mp hk
  exact mem_image.mpr ⟨k,mem_filter.mpr ⟨h (mem_Icc.mpr ⟨u,t.le⟩),
    h (mem_Icc.mpr ⟨by omega,t⟩)⟩,rfl⟩

theorem slab_disjoint (T : Tour f S) (h : j ≤ k) (l' : l ≤ S.card) (j' : j ≤ S.card) :
    Disjoint (T.slab i j) (T.slab k l) := by
  refine disjoint_left.mpr fun _ m n ↦ ?_
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨y,hy,eq⟩ := mem_image.mp n
  obtain ⟨_,xj⟩ := mem_Ico.mp hx
  obtain ⟨ky,yl⟩ := mem_Ico.mp hy
  exact xj.not_ge ((h.trans ky).trans (T.inj (yl.trans_le l') (xj.trans_le j') eq).le)

theorem slab_ne (T : Tour f S) (h : i < j) : (T.slab i j).Nonempty :=
  ⟨T.edge i,mem_image.mpr ⟨i,mem_Ico.mpr ⟨le_rfl,h⟩,rfl⟩⟩

theorem linked (T : Tour f S) (a : i < j) (b : k < l)
    (u : j ≤ S.card) (v : l ≤ S.card) (d : Disjoint (T.slab i j) (T.slab k l))
    (c : T.x i = T.x l ∧ T.x j = T.x k ∨ T.x i = mate (T.x k) ∧ T.x j = mate (T.x l)) :
    Word f (T.slab i j ∪ T.slab k l) := by
  refine ⟨(T.slab_ne a).mono subset_union_left,?_⟩
  rw [sum_union d,T.telescope a.le u,T.telescope b.le v]
  rcases c with ⟨r,s⟩|⟨r,s⟩
  · rw [r,s]; abel
  rw [r,s,opposite,opposite]; abel

theorem implies_direct {σ : V → Bool} {W : Finset I} (ok : Direct f σ W)
    (a : i ≤ j) (u : j ≤ S.card) (m : T.slab i j ⊆ W) :
    recolor σ (T.x i) = recolor σ (T.x j) := by
  induction j, a using Nat.le_induction with
  | base => rfl
  | succ j le ih =>
    have eq := ok (T.edge j) (m (mem_image.mpr ⟨j,mem_Ico.mpr ⟨le,by omega⟩,rfl⟩))
    refine (ih (by omega) ?_).trans ?_
    · exact (image_mono T.edge (Ico_subset_Ico_right (Nat.le_succ j))).trans m
    rcases T.arc j u with ⟨l,r⟩|⟨l,r⟩
    · rw [l,r,eq]
    rw [l,r]
    simpa [recolor,mate] using eq.symm

end Tour
end GroupOptimization.GeneralDeltaIP.AstraWalks.Trails
