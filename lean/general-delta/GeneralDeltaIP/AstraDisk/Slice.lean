import GeneralDeltaIP.AstraDisk.ArcSplit
import GeneralDeltaIP.AstraDisk.Stitch

/-! # A disk with two prescribed spokes -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Metric
open scoped Classical OnePoint

variable {a b c x y z : Sphere} {A B C D E X P Q R T U V W : Set Sphere}
    {Y F : Sphere → Set Sphere} {G H : Set Sphere → Set Sphere}

structure Slice (X A : Set Sphere) (c x y : Sphere) (P Q U : Set Sphere) : Prop where
  mark : x ∈ X
  mark' : y ∈ X
  arc : Arc x y A
  left : Arc c x P
  right : Arc c y Q
  lp : P ∩ A = {x}
  rq : Q ∩ A = {y}
  hit : P ∩ Q = {c}
  poly : PTrace (A ∪ (P ∪ Q))
  circle : Jordan (A ∪ (P ∪ Q))
  side : Region (A ∪ (P ∪ Q))ᶜ U

lemma Slice.swap (s : Slice X A c x y P Q U) : Slice X A c y x Q P U := by
  refine ⟨s.mark',s.mark,s.arc.reverse,s.right,s.left,s.rq,s.lp,
    (inter_comm _ _).trans s.hit,?_,?_,?_⟩ <;>
    rw [union_comm Q] <;> first | exact s.poly | exact s.circle | exact s.side

lemma Slice.base (s : Slice X A c x y P Q U) (ends : A ∩ X ⊆ {x,y}) :
    ∃ Y G, Fan X A c U Y G ∧ Y x = P ∧ Y y = Q := by
  let Y := fun z : Sphere ↦ if z = x then P else Q
  have xp : Y x = P := ite_eq_left rfl
  have yq : Y y = Q := ite_eq_right s.arc.ne.symm
  have rim := s.circle.rim s.side
  have bound : ∀ p ∈ A ∩ X, Y p = P ∧ p = x ∨ Y p = Q ∧ p = y := by
    intro p hp
    rcases ends hp with hp|hp
    · exact .inl ⟨hp.symm ▸ xp,hp⟩
    have e := mem_singleton_iff.mp hp
    exact .inr ⟨e.symm ▸ yq,e⟩
  have pp : PTrace P := by
    have trace : PTrace (P ∪ (A ∪ Q)) := by rw [union_left_comm]; exact s.poly
    refine trace.clip s.left.closed (s.arc.closed.union s.right.closed) ?_
    rw [inter_union_distrib_left,s.lp,s.hit]
    simp
  have qq : PTrace Q := by
    have trace : PTrace (Q ∪ (A ∪ P)) := by rw [union_left_comm,union_comm Q]; exact s.poly
    refine trace.clip s.right.closed (s.arc.closed.union s.left.closed) ?_
    rw [inter_union_distrib_left,s.rq,inter_comm Q,s.hit]
    simp
  have gap : Gap X A A := ⟨Subset.rfl,x,s.mark,y,s.mark',s.arc,ends⟩
  refine ⟨Y,fun _ ↦ U,⟨subset_union_left.trans rim,?_,?_,?_,?_,?_,?_⟩,xp,yq⟩
  · intro p hp
    rcases bound p hp with ⟨e,rfl⟩|⟨e,rfl⟩
    · rw [e]
      exact ⟨pp,s.left,(subset_union_left.trans subset_union_right).trans rim,s.lp.le⟩
    rw [e]
    exact ⟨qq,s.right,(subset_union_right.trans subset_union_right).trans rim,s.rq.le⟩
  · intro u hu v hv ne
    rcases bound u hu with ⟨e,l⟩|⟨e,l⟩ <;> rcases bound v hv with ⟨f,r⟩|⟨f,r⟩
    · exact (ne (l.trans r.symm)).elim
    · rw [e,f,s.hit]
    · rw [e,f,inter_comm,s.hit]
    exact (ne (l.trans r.symm)).elim
  · intro B b
    rw [b.unique s.arc ends, fence_eq s.arc s.mark s.mark' ends,xp,yq]
    exact ⟨s.poly,s.circle,s.circle.disk s.side,Subset.rfl⟩
  · intro B _ p hp
    apply Set.disjoint_left.mpr
    intro z hz hy
    apply s.side.2.1 hz
    right
    rcases bound p hp with ⟨e,_⟩|⟨e,_⟩
    · exact .inl (e ▸ hy)
    exact .inr (e ▸ hy)
  · intro B D b d ne
    exact (ne ((b.unique s.arc ends).trans (d.unique s.arc ends).symm)).elim
  exact Subset.antisymm (fun _ hz ↦ mem_iUnion₂.mpr ⟨_,gap,hz⟩)
    (iUnion₂_subset fun _ _ ↦ Subset.rfl)

end GroupOptimization.GeneralDeltaIP.Astra.Disk
