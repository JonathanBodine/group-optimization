import GeneralDeltaIP.AstraDisk.OppositeSides

/-! # A path to the first boundary node and nonstraddling of flaps -/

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
variable (g : NodePicture H t p J) (q : SquareLoop H t p J B s Q)
    (h : DiskSide Q U)
include g q h

lemma keep (hx : p x ∈ U) (e : neighboring H t x y) : J x y ⊆ closure U := by
  have s := q.simple.outside h.1
  have r := (g.edge x y e).1
  have sub : J x y \ {p x,p y} ⊆ Qᶜ :=
    fun z m k ↦ h.1.2.1 hx ((q.edges x y e ⟨z,k,m⟩).1 r.left)
  rcases s.determine r.remove.1.2 sub with yes|no
  · exact r.remove.2 ▸ closure_mono yes
  have miss := closure_mono no
  rw [r.remove.2,q.simple.closure s.symm.region] at miss
  rcases miss r.left with k|k
  · exact (k (subset_closure hx)).elim
  exact (h.1.2.1 hx k).elim

lemma advance (hx : p x ∈ U) (e : closeNodes H t x y) : p y ∈ closure U := by
  rcases e with rfl|e
  · exact subset_closure hx
  exact q.keep g h hx e (g.edge x y e).1.right

lemma flap (A) (m : A ∈ t '' H) : p '' A ⊆ closure U ∨ Disjoint (p '' A) U := by
  by_cases k : (p '' A ∩ U).Nonempty
  · obtain ⟨_,⟨x,n,rfl⟩,hx⟩ := k
    left
    rintro _ ⟨y,v,rfl⟩
    exact q.advance g h hx (or_iff_not_imp_left.mpr fun n' ↦ ⟨A,m,n,v,n'⟩)
  exact .inr (Set.disjoint_left.mpr fun u a b ↦ k ⟨u,a,b⟩)

lemma path (d : Divides a b' H C t) (b : BranchGrid H t B)
    (out : modelTrace H t p J B s.cellsᶜ ⊆ (closure U)ᶜ) (x : V) (hx : x ∈ nodes H t)
    (u : p x ∈ closure U) : PathToLoop H t p J Q U x := by
  by_contra no
  let P := fun y ↦ p y ∈ U ∧ ¬ PathToLoop H t p J Q U y
  have mk (y) (w : p y ∈ closure U) (n : ¬ PathToLoop H t p J Q U y) : P y :=
    ⟨((q.simple.closure h.1).le w).resolve_right (fun k ↦ n ⟨y,k,.refl⟩),n⟩
  obtain ⟨i,j,k,l,R,T,f⟩ := s.axes
  obtain ⟨v,n,_⟩ := f.outsideL
  obtain ⟨y,m⟩ := b.non v
  have ny := b.live v m
  have miss := out (nodeTrace.node (branches.inc n m) ny)
  apply miss
  have step : ∀ u ∈ nodes H t, ∀ v ∈ nodes H t, neighboring H t u v → P u → P v := by
    intro z _ w _ e r
    have inD := q.keep g h r.1 e
    refine mk w (inD (g.edge _ _ e).1.right) ?_
    rintro ⟨v,k,p⟩
    exact r.2 ⟨v,k,.head ⟨e,inD⟩ p⟩
  have c := (projectionsAndHulls d).2.1
  exact subset_closure (c.propagate P step hx (mk x u no) ny).1

end SquareLoop

end GroupOptimization.GeneralDeltaIP.Astra.Disk
