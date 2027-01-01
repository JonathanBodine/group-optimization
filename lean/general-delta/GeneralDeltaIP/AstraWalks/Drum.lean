import GeneralDeltaIP.AstraWalks.FreeRows
import GeneralDeltaIP.AstraWalks.Unroll
import GeneralDeltaIP.AstraWalks.Orbits

/-! # Communication via complete surviving rings and complementary spokes -/
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
open GeneralDeltaIP.Flow GainGraphs Finset Marks DirectedPaths FenceClosure Orbits
open scoped Classical

variable {V I G : Type} {f : I → Dart V} {γ δ : I → G} {X R : Finset V} {S : Finset I}
  {x y z : State V} {T : Finset (State V)} {i : I} {φ : State V → G}
  {Ω : Finset V → Finset (State V)} {D : Digraph (State V)} {r w n m b p : ℕ}


open Atoms
variable {a d e j : Cell r w} {h : a.Next d} {k : e.Next j} {F : Mosaic D r w}
  {s l q : ℕ} {A B : Set V} {C : Set (Cell r w)}


theorem Named.le (N : Named f D) : D ≤ directed f :=
  fun {_ _} h ↦ ⟨_,N.valid h⟩

theorem Crawl.rev (m : Crawl (directed f) A x y) :
    Crawl (directed f) A (mate y) (mate x) := by
  obtain ⟨n,p⟩ := m
  induction p with
  | refl => exact .refl n
  | tail _ e ih =>
    obtain ⟨⟨i,g⟩,k⟩ := e
    exact ⟨k,ih.2.head ⟨⟨i,Trails.backwards g⟩,ih.1⟩⟩

theorem free_of_mem (c : Component f X T) (m : x ∈ T) : x.1 ∉ X :=
  disjoint_left.mp c.outside (mem_image_of_mem _ m)

theorem confined (c : Component f X T) (xT : x ∈ T) (yT : y ∈ T)
    (p : Crawl (directed f) (X : Set V)ᶜ x z) (q : Crawl (directed f) (X : Set V)ᶜ z y) :
    z ∈ T :=
  c.maximal x xT z ⟨p,Route.trans q (c.comm yT xT).1⟩

open LinkageWall RootedWall
namespace Drum

variable {U : WallSubdivision D q} {u v e j : Cell (2*q) q} {i k : Fin q}

open private ring_component scc_strong scc_mem from GroupOptimization.EP.QuotientWallBridge
variable {Y : Mosaic D (2*q) q}

def loop (U : WallSubdivision D q) (i : Fin q) := Prod.fst '' ringVertices U i

theorem loop_walk [Fintype V] (hq : 2 ≤ q) (p : loop U i ⊆ A)
    (a : x ∈ ringVertices U i) (b : y ∈ ringVertices U i) : Crawl D A x y := by
  let Z := univ.filter fun v : State V ↦ v.1 ∉ A
  obtain ⟨C,c,_,m⟩ := ring_component hq U Z i
    (fun v h k ↦ (mem_filter.mp k).2 (p ⟨v,h,rfl⟩))
  obtain ⟨P,rfl,rfl,h⟩ := (scc_strong c).2 x (m a) y (m b)
  apply crawl
  intro v g
  by_contra n
  exact (scc_mem c (h v g)).1 (mem_filter.mpr ⟨mem_univ _,n⟩)

namespace Rolled
variable (tube : Rolled U Y)
include tube

theorem chart (m : Y.On u v x) (n : y ∈ ringVertices U i) (s : x.1 = y.1) :
    u.2 = i ∧ v.2 = i := by
  obtain ⟨e,j,b,c,d⟩ := stamped n
  have eq : x = y := (mate_cases s).resolve_right fun h ↦ tube.sheet y b.used (h ▸ (tube.stamp m).used)
  subst x
  obtain ⟨rfl,rfl⟩ := (tube.stamp m).unique b
  exact ⟨c,d⟩

theorem loops : Pairwise fun i k ↦ Disjoint (loop U i) (loop U k) := by
  intro i k n
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,a,rfl⟩ ⟨y,b,g⟩
  obtain ⟨_,_,h,c,_⟩ := stamped a
  obtain ⟨_,_,z,d,_⟩ := stamped b
  have eq : y = x := (mate_cases g).resolve_right fun t ↦ tube.sheet x h.used (t ▸ z.used)
  subst y
  obtain ⟨rfl,rfl⟩ := h.unique z
  exact n (c.symm.trans d)

theorem recv (a : Fin (2*q)) (i : Fin q) : Y.recv (a,i) ∈ ringVertices U i :=
  (tube.stamp (Y.receive _)).ring rfl rfl

theorem send (a : Fin (2*q)) (i : Fin q) : Y.send (a,i) ∈ ringVertices U i :=
  (tube.stamp (Y.sent _)).ring rfl rfl

theorem subset (i : Fin q) : Y.column i ⊆ loop U i := by
  rintro _ ⟨_,a,_,d,x,m,rfl⟩
  exact ⟨x,(tube.stamp m).ring a d,rfl⟩

theorem transfer [Fintype V] (hq : 2 ≤ q) (a : x ∈ ringVertices U i)
    (b : y ∈ ringVertices U k) (l : loop U i ⊆ A) (r : loop U k ⊆ A)
    (h : ∃ j, Mosaic.leads j i k ∧ Y.row j ⊆ A) :
    Crawl D A x y := by
  obtain ⟨j,d,e⟩ := h
  exact (loop_walk hq l a (tube.recv j i)).trans
    ((Mosaic.horizontalWalk e d).trans (loop_walk hq r (tube.send j k) b))

end Rolled
end Drum
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
