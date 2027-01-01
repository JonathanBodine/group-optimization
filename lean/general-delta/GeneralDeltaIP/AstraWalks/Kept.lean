import GeneralDeltaIP.AstraWalks.Narrow
import GeneralDeltaIP.AstraWalks.Across

/-! # A horizontal segment in a selection of columns -/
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

variable {R W : ℕ} {u v : Cell R W}

variable {N : Narrow r w R W} {Y : Mosaic D R W}

namespace Narrow
open Relation

def Keeps (N : Narrow r w R W) (Y : Mosaic D R W) (a d : Cell r w) (x y : State V) :=
  ∃ u v, N.Retains a d u v ∧ ∃ h, (Y.path u v h).toDirWalk.HasArc x y

theorem remap (N : Narrow r w R W) (t : a.Across d) :
    RunsRight (N.row a.1) (N.col a.2) (N.col d.2) := by
  unfold RunsRight
  rw [N.even]
  have p := t.2
  split at p <;> rename_i z <;> simp only [z,↓reduceIte,OrderEmbedding.lt_iff_lt] <;> omega

theorem within (N : Narrow r w R W) (t : a.Across d) (j : Fin W)
    (b : Between (N.col a.2) (N.col d.2) j) :
    N.InSpan a d (N.row a.1,j) := by
  have o := N.remap t
  unfold RunsRight at o
  rw [N.even] at o
  unfold Between at b
  refine ⟨rfl,?_⟩
  dsimp only
  split at o <;> rename_i z <;> simp only [z,↓reduceIte] <;> omega

theorem chain (N : Narrow r w R W) (Y : Mosaic D R W) (t : a.Across d) :
    ReflTransGen (N.Keeps Y a d) (Y.send (N.put a)) (Y.recv (N.put d)) := by
  have q : N.put d = (N.row a.1,N.col d.2) := by simp [put,t.1]
  rw [q]
  apply across_interval (N.remap t) (fun j ↦ Y.recv (N.row a.1,j))
    (fun j ↦ Y.send (N.row a.1,j)) _ (fun h g ↦ h.trans g)
  · intro k b l r
    rw [← Mosaic.core_start,← Mosaic.core_stop]
    apply from_arcs
    intro x y h
    have z := N.within t k b
    exact ⟨_,_,.inr (.inr ⟨t,z,z,fun _ ↦
      ⟨fun e ↦ l (congrArg Prod.snd e),fun e ↦ r (congrArg Prod.snd e)⟩⟩),_,h⟩
  intro k j b c m
  let u := (N.row a.1,k)
  let v := (N.row a.1,j)
  have h : Cell.Next u v := .inr (.inl m)
  have p := @from_arcs _ _ (Y.path u v h) (N.Keeps Y a d) (fun x y e ↦
    ⟨u,v,.inr (.inr ⟨t,N.within t k b,N.within t j c,fun e ↦ (m.ne e).elim⟩),h,e⟩)
  rw [Y.start,Y.stop,ite_eq_right m.ne,ite_eq_right m.ne] at p
  exact p

theorem endpoints (m : N.Along a d u v) (p : u.Next v) (n : u ≠ v) :
    u ≠ N.put d ∧ v ≠ N.put a := by
  have h := m.1.1.trans m.2.1.1.symm
  rcases p with e|⟨_,p⟩|⟨e,_⟩
  · exact (n e).elim
  · rw [m.1.1,N.even] at p
    have x := m.1.2
    have y := m.2.1.2
    constructor <;> intro eq <;> have q := congrArg Prod.snd eq <;> simp only [put] at q <;>
      split at p <;> rename_i z <;> simp only [z,↓reduceIte] at x y <;> omega
  omega

theorem trace (t : a.Across d) (l : N.Retains a d u v) (h : u.Next v)
    (m : x ∈ (Y.path u v h).verts) (first : x ≠ Y.send (N.put a)) (last : x ≠ Y.recv (N.put d)) :
    ∃ u v, N.Retains a d u v ∧ Y.On u v x := by
  obtain ⟨_,g⟩ := (l.resolve_left (fun l ↦ t.ne l.1)).resolve_left
    (fun l ↦ by have := t.1; have := l.1.1; omega)
  by_cases eq : u = v
  · exact ⟨u,v,l,h,m,.inl eq⟩
  obtain ⟨i,j⟩ := endpoints g h eq
  by_cases e : x = (Y.path u v h).start
  · rw [Y.start,ite_eq_right eq] at e
    subst x
    exact ⟨u,u,.inr (.inr ⟨t,g.1,g.1,fun _ ↦ ⟨fun k ↦ first (congrArg Y.send k),i⟩⟩),Y.sent _⟩
  by_cases f : x = (Y.path u v h).finish
  · rw [Y.stop,ite_eq_right eq] at f
    subst x
    exact ⟨v,v,.inr (.inr ⟨t,g.2.1,g.2.1,fun _ ↦ ⟨j,fun k ↦ last (congrArg Y.recv k)⟩⟩),Y.receive _⟩
  exact ⟨u,v,l,h,m,.inr ⟨e,f⟩⟩

end Narrow
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
