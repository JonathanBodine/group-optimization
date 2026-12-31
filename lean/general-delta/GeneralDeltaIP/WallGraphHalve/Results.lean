import GeneralDeltaChallenges.WallGraphQuota
import GeneralDeltaIP.WallGraphSector.Results

/-! # Dividing the marks of a connected vertex set with bounded degree -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Relations
open scoped Classical

variable {M V : Type} {a b : M → V} {X : Set M} {S A P C : Set V} {u : V}

private theorem tied_singleton (a b : M → V) (X : Set M) (v : V) :
    Tied a b X {v} := by
  rintro w _ _ rfl _ rfl
  rfl

/-- A vertex of the first side can be added to the other side while
preserving its connectivity, even if the other side starts empty. -/
private theorem attachment (conn : Tied a b X S) (out : Tied a b X (S \ P))
    (subP : P ⊆ S) (ne : P.Nonempty) : ∃ u ∈ P, Tied a b X (insert u (S \ P)) := by
  by_cases other : (S \ P).Nonempty
  · obtain ⟨v,hv⟩ := other
    by_contra! bad
    have sub : S ⊆ S \ P := by
      apply conn.closed _ hv.1 hv
      intro x _ hx y hy edge
      exact ⟨hy,fun hit ↦ bad y hit (out.adjoin hx edge)⟩
    obtain ⟨x,hx⟩ := ne
    exact (sub (subP hx)).2 hx
  obtain ⟨x,hx⟩ := ne
  rw [Set.not_nonempty_iff_eq_empty.mp other]
  exact ⟨x,hx,by simpa using tied_singleton a b X x⟩

/-- Extend a potential across a component of the punctured set by
giving the entire component the value at the removed vertex. -/
private theorem without_component (conn : Tied a b X P)
    (comp : Component a b X (P \ {u}) S C) : Tied a b X (P \ C) := by
  intro w eq x hx y hy
  let z : Bits V := fun v ↦ if v ∈ C then w u else w v
  have boundary (v) (hv : v ∈ C) (t) (ht : t ∈ P) (miss : t ∉ C)
      (edge : Adj a b X v t) : t = u :=
    by_contra fun ne ↦ miss (comp.extend v hv t ⟨ht,ne⟩ edge)
  have flat : ∀ v ∈ P, ∀ t ∈ P, Adj a b X v t → z v = z t := by
    intro v hv t ht edge
    by_cases i : v ∈ C
    · by_cases j : t ∈ C
      · simp [z,i,j]
      rw [show z v = w u from ite_eq_left i,show z t = w t from ite_eq_right j,
        boundary v i t ht j edge]
    by_cases j : t ∈ C
    · rw [show z v = w v from ite_eq_right i,show z t = w u from ite_eq_left j,
        boundary t j v hv i edge.flip]
    simpa only [z,ite_eq_right i,ite_eq_right j] using eq v ⟨hv,i⟩ t ⟨ht,j⟩ edge
  simpa only [z,ite_eq_right hx.2,ite_eq_right hy.2] using conn z flat x hx.1 y hy.1

private theorem rest_tied {B : Set V} (sub : P ⊆ S) (conn : Tied a b X P)
    (hu : u ∈ P) (attach : Tied a b X (insert u (S \ P)))
    (comp : Component a b X (P \ {u}) B C) : Tied a b X (S \ C) := by
  have inside : C ⊆ P := comp.within.trans Set.sdiff_subset
  have miss : u ∉ C := fun h ↦ (comp.within h).2 rfl
  have eq : S \ C = (P \ C) ∪ insert u (S \ P) := by grind
  rw [eq]
  exact (without_component conn comp).merge attach ⟨u,⟨hu,miss⟩,Set.mem_insert ..⟩

private theorem union_bound [Fintype V] (F : Set (Set V)) (k : ℕ)
    (small : ∀ B ∈ F, B.ncard ≤ k) : (⋃₀ F).ncard ≤ F.ncard * k := by
  induction F, F.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert B F new _ ih =>
    rw [Set.sUnion_insert,Set.ncard_insert_of_notMem new,Nat.succ_mul,Nat.add_comm _ k]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (small B (Set.mem_insert _ _))
      (ih fun C h ↦ small C (Set.mem_insert_of_mem _ h)))

theorem halve : Halve := by
  intro M V _ a b X S A d k deg conn marks pos many
  let choices := {P : Set V | P ⊆ S ∧ Tied a b X P ∧ Tied a b X (S \ P) ∧
    k ≤ (P ∩ A).ncard}
  have start : S ∈ choices := by
    refine ⟨Set.Subset.rfl,conn,?_,?_⟩
    · rw [Set.sdiff_self]
      exact fun _ _ _ h ↦ h.elim
    rw [Set.inter_eq_self_of_subset_right marks]
    exact (Nat.le_mul_of_pos_left k (by omega)).trans many
  obtain ⟨P,⟨sub,tied,out,enough⟩,least⟩ :=
    Set.exists_min_image choices Set.ncard choices.toFinite ⟨_,start⟩
  refine ⟨P,S \ P,sub,Set.sdiff_subset,Set.disjoint_left.mpr (fun _ h g ↦ g.2 h),
    tied,out,enough,?_⟩
  obtain ⟨v,hv,_⟩ := (Set.ncard_pos (P ∩ A).toFinite).mp (pos.trans enough)
  obtain ⟨u,hu,attach⟩ := attachment conn out sub ⟨v,hv⟩
  let N := {v ∈ P \ {u} | Adj a b X u v}
  let C := fun v ↦ sector a b X (P \ {u}) {v}
  have parts (v) (hv : v ∈ N) : Component a b X (P \ {u}) {v} (C v) :=
    makeComponent a b X _ _ (Set.singleton_subset_iff.mpr hv.1) (tied_singleton _ _ _ _)
  have small (v) (hv : v ∈ N) : (C v ∩ A).ncard ≤ k := by
    have comp := parts v hv
    have strict : C v ⊂ P :=
      ⟨comp.within.trans Set.sdiff_subset,fun rev ↦ (comp.within (rev hu)).2 rfl⟩
    by_contra! big
    exact (Set.ncard_lt_ncard strict).not_ge (least _ ⟨strict.1.trans sub,comp.tied,
      rest_tied sub tied hu attach comp,big.le⟩)
  have cover : P ⊆ insert u (⋃₀ (C '' N)) := by
    apply tied.closed _ hu (Set.mem_insert ..)
    intro i _ hi j hj edge
    by_cases eq : j = u
    · exact .inl eq
    right
    rcases hi with rfl|⟨_,⟨w,hw,rfl⟩,hit⟩
    · have near : j ∈ N := ⟨⟨hj,eq⟩,edge⟩
      exact ⟨_,⟨j,near,rfl⟩,(parts j near).contains rfl⟩
    exact ⟨_,⟨w,hw,rfl⟩,(parts w hw).extend _ hit _ ⟨hj,eq⟩ edge⟩
  let F := (fun v ↦ C v ∩ A) '' N
  have size : F.ncard ≤ d :=
    le_trans Set.ncard_image_le ((Set.ncard_le_ncard (show N ⊆ {v | Adj a b X u v} from
      fun _ h ↦ h.2)).trans (deg u))
  have bound : (⋃₀ F).ncard ≤ d*k := by
    refine (union_bound F k ?_).trans (Nat.mul_le_mul_right _ size)
    rintro _ ⟨w,hw,rfl⟩
    exact small w hw
  have all : A ⊆ ({u} ∪ ⋃₀ F) ∪ ((S \ P) ∩ A) := by
    intro i hi
    by_cases hp : i ∈ P
    · rcases cover hp with eq|⟨_,⟨w,hw,rfl⟩,hit⟩
      · exact .inl (.inl eq)
      exact .inl (.inr ⟨_,⟨w,hw,rfl⟩,hit,hi⟩)
    exact .inr ⟨⟨marks hi,hp⟩,hi⟩
  have total := (Set.ncard_le_ncard all).trans (Set.ncard_union_le _ _)
  have first := Set.ncard_union_le ({u} : Set V) (⋃₀ F)
  rw [Set.ncard_singleton] at first
  rw [Nat.add_mul] at many
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
