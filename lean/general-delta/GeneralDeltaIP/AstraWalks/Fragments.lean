import GeneralDeltaIP.AstraWalks.LeafSize

/-! # Splitting the ordered occurrences into simple paths inside the leaf -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Cells

open Finset GroupSFM GroupSFM.Machine GainGraphs GroupConstrainedIP
open Paper.S6.Orders
open scoped Classical

variable {n e C K : ℕ}

namespace Leaf

namespace Stream
variable {L : Stream n} {B : Finset (Mask n)} {T : Mask n} {i j k : ℕ}


def cuts (L : Stream n) (B : Finset (Mask n)) :=
  L.starts ∪ (L.skip B).image Nat.succ

def tag (L : Stream n) (B : Finset (Mask n)) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i+1 ∈ L.cuts B then i+1 else L.tag B i

theorem tag_mem (h : i < L.size) : L.tag B i ∈ L.cuts B := by
  induction i with
  | zero => exact mem_union_left _ (L.zero h)
  | succ i ih => rw [tag]; split; assumption; exact ih (by omega)

theorem tag_le : L.tag B i ≤ i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [tag]; split <;> omega

theorem tag_mono (L : Stream n) (B : Finset (Mask n)) : Monotone (L.tag B) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [tag]
  split
  · exact tag_le.trans (Nat.le_succ _)
  exact le_rfl

theorem uncut (a : L.tag B i = L.tag B j) (l : i < k) (u : k ≤ j) : k ∉ L.cuts B := by
  intro m
  have p : L.tag B k = k := by cases k with
    | zero => rfl
    | succ k => simp [tag,m]
  have e := tag_mono L B u
  have h : L.tag B i ≤ i := tag_le
  omega

theorem kept_info (h : i ∈ L.kept B T) :
    i < L.size ∧ i ∉ L.skip B ∧ L.inside T i := by
  obtain ⟨l,t⟩ := mem_filter.mp h
  exact ⟨mem_range.mp (mem_sdiff.mp l).1,(mem_sdiff.mp l).2,t⟩

theorem start_out (a : L.tag B i = L.tag B j) (l : i < k) (u : k ≤ j) : k ∉ L.starts :=
  fun p ↦ uncut a l u (mem_union_left _ p)

theorem skip_out (a : L.tag B i = L.tag B j) (l : i ≤ k) (u : k < j) : k ∉ L.skip B :=
  fun p ↦ uncut a (Nat.lt_succ_of_le l) u (mem_union_right _ (mem_image_of_mem _ p))

theorem span (h : Depends B T) (p : i ∈ L.kept B T) (q : j ∈ L.kept B T)
    (a : L.tag B i = L.tag B j) (l : i ≤ k) (u : k ≤ j) : k ∈ L.kept B T := by
  have t := (kept_info q).1
  induction k, l using Nat.le_induction with
  | base => exact p
  | succ k le ih =>
    by_cases e : k+1 = j
    · exact e.symm ▸ q
    have m := skip_out a (show i ≤ k+1 by omega) (by omega)
    have y : L.x (k+1) ∈ T := by
      rw [← L.follows k (by omega) (start_out a (by omega) u)]
      exact (kept_info (ih (by omega))).2.2.2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),m⟩,y,(h _ _ ?_).mp y⟩
    intro b mb
    exact Classical.byContradiction fun f ↦ m (mem_union_right _ (mem_biUnion.mpr
      ⟨b,mb,mem_filter.mpr ⟨mem_range.mpr (by omega),f⟩⟩))

def group (L : Stream n) (B : Finset (Mask n)) (T : Mask n) (k : ℕ) :=
  (L.kept B T).filter fun i ↦ L.tag B i = k

theorem path (h : Depends B T) (m : k ∈ (L.kept B T).image (L.tag B)) :
    L.Path T (L.group B T k) := by
  let S := L.group B T k
  have u : S.Nonempty := by
    obtain ⟨i,z,e⟩ := mem_image.mp m
    exact ⟨i,mem_filter.mpr ⟨z,e⟩⟩
  let i := S.min' u
  let j := S.max' u
  have a : i ∈ S := min'_mem ..
  have b : j ∈ S := max'_mem ..
  obtain ⟨p,r⟩ := mem_filter.mp a
  obtain ⟨q,s⟩ := mem_filter.mp b
  have z := r.trans s.symm
  have l : i ≤ j := le_max' S _ a
  have t := (kept_info q).1
  have eq : S = Icc i j := by
    ext x
    constructor
    · exact fun v ↦ mem_Icc.mpr ⟨min'_le S _ v,le_max' S _ v⟩
    intro v
    obtain ⟨e,f⟩ := mem_Icc.mp v
    exact mem_filter.mpr ⟨span h p q z e f,
      le_antisymm ((tag_mono L B f).trans_eq s) (r.symm.trans_le (tag_mono L B e))⟩
  refine ⟨i,j,l,eq,fun _ g ↦ (kept_info (mem_filter.mp g).1).2.2,?_,
    L.simple i j l t (disjoint_left.mpr fun _ v ↦ start_out z (mem_Ioc.mp v).1 (mem_Ioc.mp v).2)
      (disjoint_left.mpr fun x v g ↦ ?_)⟩
  · intro x v
    obtain ⟨a,b⟩ := mem_Ico.mp v
    exact L.follows _ (by omega) (start_out z (by omega) b)
  exact (kept_info (mem_filter.mp (eq.symm.subset v)).1).2.1
    (mem_union_left _ (mem_union_left _ g))

end Stream

theorem leafData : LeafData := by
  intro n L C B T p h
  have d := h.skipped p
  let U := (L.kept B T).image (L.tag B)
  let e := U.equivFin.symm
  refine ⟨d,h.light p,U.card,fun i ↦ L.group B T (e i),?_,fun i ↦ Stream.path h.leaf (e i).2,?_,?_⟩
  · have sub : U ⊆ L.cuts B := by
      intro x m
      obtain ⟨i,a,rfl⟩ := mem_image.mp m
      exact Stream.tag_mem (Stream.kept_info a).1
    exact (card_le_card sub).trans ((card_union_le ..).trans
      (Nat.add_le_add h.count (card_image_le.trans d)))
  · intro i j g
    exact disjoint_left.mpr fun _ a b ↦ g (e.injective
      (Subtype.ext ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)))
  ext x
  constructor
  · intro g
    obtain ⟨_,_,t⟩ := mem_biUnion.mp g
    exact (mem_filter.mp t).1
  intro a
  obtain ⟨i,b⟩ := e.surjective ⟨_,mem_image_of_mem _ a⟩
  exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨a,by rw [b]⟩⟩

end Leaf
end GroupOptimization.GeneralDeltaIP.AstraWalks.Cells
