import GeneralDeltaIP.AstraWalks.Crawl

/-! # Restriction to exactly the arcs of the fence -/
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

namespace Mosaic

theorem Arc.adj (a : F.Arc x y) : D.Adj x y := by
  obtain ⟨_,_,_,e⟩ := a
  exact (is_arc e).1

theorem Arc.used (a : F.Arc x y) : F.Uses x ∧ F.Uses y := by
  obtain ⟨i,d,h,e⟩ := a
  exact ⟨⟨i,d,h,(is_arc e).2.1⟩,⟨i,d,h,(is_arc e).2.2⟩⟩

def graph (F : Mosaic D r w) : Digraph (State V) := ⟨F.Arc⟩

def tight (F : Mosaic D r w) : Mosaic F.graph r w where
  recv := F.recv
  send := F.send
  path := fun a d h ↦
    ⟨⟨(F.path a d h).verts,(F.path a d h).nonempty,
      chain_of_arcs (P := F.path a d h) fun _ _ e ↦ ⟨_,_,h,e⟩⟩,(F.path a d h).nodup⟩
  start := F.start
  stop := F.stop
  single := F.single
  unique := F.unique

theorem same {t : State V} (N : Named f D) (a : F.Arc x y) (b : F.Arc z t)
    (h : N.edge a.adj = N.edge b.adj) : x = z ∧ y = t := by
  have k := N.valid a.adj
  rw [h] at k
  have m := a.used.1
  have n := b.used.2
  rcases k with ⟨p,q⟩|⟨p,q⟩ <;> rcases N.valid b.adj with ⟨u,v⟩|⟨u,v⟩
  · exact ⟨p.trans u.symm,q.trans v.symm⟩
  · exact (m.ne (by rw [p]; rwa [v] at n)).elim
  · exact (n.ne (by rw [v]; rwa [p] at m)).elim
  exact ⟨p.trans u.symm,q.trans v.symm⟩

end Mosaic
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
