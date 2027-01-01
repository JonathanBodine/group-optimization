import GeneralDeltaIP.AstraDisk.OrderAtTile

/-! # Opposite sides in an arbitrary drawn grid model -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {a b' : E → V} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

namespace SquareLoop
variable [Finite V] (g : NodePicture H t p J) (b : BranchGrid H t B)
    (q : SquareLoop H t p J B s Q)
include g b q

lemma across (l : linkedSet R) (off : Disjoint s.border R) (hi : i ∈ s.border)
    (hj : j ∈ s.border) (ne : i ≠ j) (il : ∃ u ∈ R, linked i u) (jl : ∃ v ∈ R, linked j v) :
    ∃ a ∈ Q ∩ nodeTrace H t p J (B i), ∃ c ∈ Q ∩ nodeTrace H t p J (B j),
      ∃ P ⊆ modelTrace H t p J B (insert i (insert j R)),
      Arc a c P ∧ P \ {a,c} ⊆ Qᶜ ∧ ((P \ {a,c}) ∩ modelTrace H t p J B R).Nonempty := by
  obtain ⟨u,hu,e⟩ := il
  obtain ⟨v,hv,f⟩ := jl
  have m := b.connected g ⟨u,hu⟩ l
  have left := b.connected g ⟨i,mem_insert i R⟩ (l.add hu e)
  have right := b.connected g ⟨j,mem_insert j R⟩ (l.add hv f)
  have both : modelTrace H t p J B (insert i R) ∩ modelTrace H t p J B (insert j R) ⊆
      modelTrace H t p J B R := by
    apply Subset.trans (b.cross g)
    apply modelTrace.mono
    rintro w ⟨eq|k,eq'|k'⟩
    · exact (ne (eq.symm.trans eq')).elim
    all_goals assumption
  have hit : (modelTrace H t p J B (insert i R) ∩ modelTrace H t p J B (insert j R)).Nonempty :=
    m.nonempty.mono (subset_inter (modelTrace.mono (subset_insert ..))
      (modelTrace.mono (subset_insert ..)))
  have dis := (b.disjoint g off).mono q.cover both
  have non {k} (hk : k ∈ s.border) : (Q ∩ modelTrace H t p J B (insert k R)).Nonempty :=
    (q.pieces k hk).nonempty.mono (inter_subset_inter_right _
      (nodeTrace.mono (branches.inc (mem_insert k R))))
  obtain ⟨a,ha,c,hc,P,sub,r,w,k⟩ := shortArc (g.poly _) (g.poly _) left right hit
    q.simple.closed dis (non hi) (non hj)
  refine ⟨a,b.piece g q off ha,c,b.piece g q off hc,P,sub.trans ?_,r,w,
    k.mono (inter_subset_inter_right _ both)⟩
  exact union_subset (modelTrace.mono (insert_subset_insert (subset_insert ..)))
    (modelTrace.mono (subset_insert ..))

lemma separate :
    ∃ U, DiskSide Q U ∧ modelTrace H t p J B s.core ⊆ U ∧
      modelTrace H t p J B s.cellsᶜ ⊆ (closure U)ᶜ := by
  obtain ⟨i,j,k,l,R,T,f⟩ := s.axes
  have inner : Disjoint s.border s.core := Set.disjoint_left.mpr fun _ h ↦ h.2
  have outer : Disjoint s.border s.cellsᶜ :=
    Set.disjoint_left.mpr fun _ h m ↦ m h.1
  obtain ⟨a,ha,c,hc,P,pt,r,sub,meet⟩ := q.across g b s.linkedCore inner f.first f.second
    f.distinct.1 f.insideL f.insideR
  obtain ⟨w,hw,z,hz,A,at',t',out,hit⟩ := q.across g b s.linkedOutside outer f.third f.fourth
    f.distinct.2 f.outsideL f.outsideR
  have alt := f.alternate g b q ha hc hw hz
  have dis := (b.disjoint g f.dis).mono pt at'
  obtain ⟨U,V,spl⟩ := q.simple.partition
  obtain ⟨U,u,inp⟩ : ∃ U, Region Qᶜ U ∧ P \ {a,c} ⊆ U := by
    rcases spl.determine r.remove.1.2 sub with m|m
    · exact ⟨_,spl.region,m⟩
    exact ⟨_,spl.symm.region,m⟩
  have sides := q.simple.outside u
  have n := (sides.determine t'.remove.1.2 out).resolve_left (alt.force q.simple u r t' dis inp)
  have inc (S : Set (Squares m)) (h : Disjoint s.border S) : modelTrace H t p J B S ⊆ Qᶜ :=
    fun _ v w ↦ Set.disjoint_left.mp (b.disjoint g h) (q.cover w) v
  exact ⟨U,q.simple.disk u,
    u.include (b.connected g ⟨_,f.insideL.choose_spec.1⟩ s.linkedCore)
      (inc _ inner) (meet.mono (inter_subset_inter_left _ inp)),
    sides.symm.region.include (b.connected g ⟨_,f.outsideL.choose_spec.1⟩ s.linkedOutside)
      (inc _ outer) (hit.mono (inter_subset_inter_left _ n))⟩

end SquareLoop

end GroupOptimization.GeneralDeltaIP.Astra.Disk
