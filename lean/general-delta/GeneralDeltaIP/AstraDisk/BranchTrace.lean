import GeneralDeltaIP.AstraDisk.NodeTrace

/-! # Connectivity and intersections for grid-model traces -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function
open scoped Classical

variable {E V : Type} {H : Set E} {t : E → Set V} {C X Y : Set V}
    {p : V → Sphere} {J : V → V → Set Sphere} {m : ℕ} {B : Squares m → Set V}
    {R T : Set (Squares m)} {U W Q : Set Sphere} {s d : Tile m} {i j : Squares m}
    {x y z : V}

lemma nodeConnected.propagate (c : nodeConnected H t X) (P : V → Prop)
    (step : ∀ u ∈ X, ∀ v ∈ X, neighboring H t u v → P u → P v)
    {x : V} (m : x ∈ X) (w : P x) {y : V} (n : y ∈ X) : P y := by
  have eq := c (fun u ↦ if P u then 1 else 0) (by
    intro u a v b e
    have iff : P u ↔ P v := ⟨step u a v b e,step v b u a e.symm⟩
    simp [iff]) x m y n
  by_contra off
  simp [w,off] at eq

lemma NodePicture.connected (g : NodePicture H t p J)
    (live : X ⊆ nodes H t) (non : X.Nonempty) (c : nodeConnected H t X) :
    IsConnected (nodeTrace H t p J X) := by
  obtain ⟨x,h⟩ := non
  let F := connectedComponentIn (nodeTrace H t p J X)
  have same (u) (m : u ∈ X) : F (p x) = F (p u) := by
    apply c.propagate (fun y ↦ F (p x) = F (p y)) _ h rfl m
    intro i a j b e eq
    have l := (g.edge _ _ e).1
    exact eq.trans (connectedComponentIn_eq
      (l.connected.2.subset_connectedComponentIn l.left (nodeTrace.edge e a b) l.right))
  have eq : nodeTrace H t p J X = F (p x) := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro w k
    rcases nodeTrace.mem.mp k with ⟨u,m,rfl⟩|⟨u,m,v,n,e,q⟩
    · rw [same u m.1]
      exact mem_connectedComponentIn (nodeTrace.node m.1 m.2)
    rw [same u m]
    have l := (g.edge _ _ e).1
    exact l.connected.2.subset_connectedComponentIn l.left (nodeTrace.edge e m n) q
  rw [eq]
  exact isConnected_connectedComponentIn_iff.mpr (nodeTrace.node h (live h))

def linkedSet (R : Set (Squares m)) :=
  ∀ P : Squares m → Prop, (∀ i ∈ R, ∀ j ∈ R, linked i j → P i → P j) →
    ∀ i ∈ R, P i → ∀ j ∈ R, P j

lemma branches.mem {u : V} : u ∈ branches B R ↔ ∃ i ∈ R, u ∈ B i := by simp [branches]

lemma branches.inc (h : i ∈ R) : B i ⊆ branches B R := subset_biUnion_of_mem h

lemma branches.mono (h : R ⊆ T) : branches B R ⊆ branches B T := by
  intro u m
  obtain ⟨i,n,k⟩ := branches.mem.mp m
  exact branches.inc (h n) k

lemma modelTrace.mono (h : R ⊆ T) : modelTrace H t p J B R ⊆ modelTrace H t p J B T :=
  nodeTrace.mono (branches.mono h)

namespace BranchGrid
variable (b : BranchGrid H t B)
include b

lemma liveSet : branches B R ⊆ nodes H t := by
  intro u m
  obtain ⟨i,_,h⟩ := branches.mem.mp m
  exact b.live i h

lemma unique (x : V) (h : x ∈ B i) (k : x ∈ B j) : i = j :=
  by_contra fun ne ↦ Set.disjoint_left.mp (b.dis ne) h k

lemma inter (R T : Set (Squares m)) :
    branches B R ∩ branches B T ⊆ branches B (R ∩ T) := by
  rintro u ⟨h,k⟩
  obtain ⟨i,n,l⟩ := branches.mem.mp h
  obtain ⟨j,v,w⟩ := branches.mem.mp k
  obtain rfl := b.unique u l w
  exact branches.mem.mpr ⟨i,⟨n,v⟩,l⟩

lemma disjoint (g : NodePicture H t p J) (h : Disjoint R T) :
    Disjoint (modelTrace H t p J B R) (modelTrace H t p J B T) := by
  apply g.disjoint
  rw [Set.disjoint_iff_inter_eq_empty]
  apply Set.eq_empty_of_subset_empty ((b.inter _ _).trans ?_)
  simp [Set.disjoint_iff_inter_eq_empty.mp h,branches]

lemma connected (g : NodePicture H t p J) (non : R.Nonempty) (r : linkedSet R) :
    IsConnected (modelTrace H t p J B R) := by
  obtain ⟨q,h⟩ := non
  refine g.connected b.liveSet ((b.non q).mono (branches.inc h)) ?_
  intro f hf x hx y hy
  obtain ⟨u,k,l⟩ := branches.mem.mp hx
  obtain ⟨v,n,o⟩ := branches.mem.mp hy
  have eq (i) (a : i ∈ R) := b.tied i f (fun _ w _ z ↦
    hf _ (branches.inc a w) _ (branches.inc a z))
  apply r (fun j ↦ ∀ w ∈ B j, f x = f w) _ u k (eq u k x l) v n y o
  intro i hi j hj e old w z
  obtain ⟨x',u',y',v',k'⟩ := b.link _ _ e
  exact (old x' u').trans ((hf x' (branches.inc hi u') y' (branches.inc hj v') k').trans
    (eq j hj y' v' w z))

end BranchGrid

end GroupOptimization.GeneralDeltaIP.Astra.Disk
