import GeneralDeltaIP.AstraWalks.Kept

/-! # Taking a subfence and tracking the paths and the occupied tiles -/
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

theorem path (N : Narrow r w R W) (Y : Mosaic D R W) (a d : Cell r w) (h : a.Next d) :
    ∃ P : DirPath D,
      P.start = (if a = d then Y.recv (N.put a) else Y.send (N.put a)) ∧
      P.finish = (if a = d then Y.send (N.put d) else Y.recv (N.put d)) ∧
      (∀ x y, P.toDirWalk.HasArc x y → N.Keeps Y a d x y) ∧
      (∀ x, x ∈ P.verts → Y.Uses x) ∧
      ∀ x, Occupies P (a = d) x → ∃ u v, N.Retains a d u v ∧ Y.On u v x := by
  rcases h with rfl|t|t
  · simp only [↓reduceIte]
    have i : N.Retains a a (N.put a) (N.put a) := .inl ⟨rfl,rfl,rfl⟩
    exact ⟨Y.core _,Mosaic.core_start,Mosaic.core_stop,fun _ _ e ↦ ⟨_,_,i,_,e⟩,
      fun _ e ↦ ⟨_,_,_,e⟩,fun _ e ↦ ⟨_,_,i,Mosaic.core_mem.mpr e.1⟩⟩
  · simp only [t.ne,↓reduceIte]
    obtain ⟨P,l,r,o⟩ := subpath_exists D (N.chain Y t)
      (by rintro _ _ ⟨u,v,_,_,e⟩; exact (is_arc e).1)
    refine ⟨P,l,r,o,?_,?_⟩
    · intro x m
      by_cases n : x = P.start
      · rw [n,l]; exact (Y.sent _).used
      obtain ⟨y,e⟩ := local_arc m n
      obtain ⟨u,v,_,h,a⟩ := o _ _ e
      exact ⟨u,v,h,(is_arc a).2.2⟩
    intro x m
    obtain ⟨s,z⟩ := m.2.resolve_left id
    obtain ⟨y,e⟩ := local_arc m.1 s
    obtain ⟨u,v,k,h,a⟩ := o _ _ e
    rw [l] at s
    rw [r] at z
    exact trace t k h (is_arc a).2.2 s z
  · have u : Cell.Next (N.put a) (N.put d) := .inr (.inr
      ⟨N.adj _ _ t.1,congrArg N.col t.2⟩)
    have i : N.Retains a d (N.put a) (N.put d) := .inr (.inl ⟨t,rfl,rfl⟩)
    refine ⟨Y.path _ _ u,?_,?_,fun _ _ e ↦ ⟨_,_,i,_,e⟩,
      fun _ e ↦ ⟨_,_,_,e⟩,fun _ e ↦ ⟨_,_,i,_,e.1,.inr (e.2.resolve_left t.ne)⟩⟩ <;>
      simp [Y.start,Y.stop,t.ne,N.inj.ne t.ne]

structure CutOut (N : Narrow r w R W) (Y : Mosaic D R W) (F : Mosaic D r w) : Prop where
  recv : ∀ a, F.recv a = Y.recv (N.put a)
  send : ∀ a, F.send a = Y.send (N.put a)
  arcs : ∀ a d h x y, (F.path a d h).toDirWalk.HasArc x y → N.Keeps Y a d x y
  tiles : ∀ {a d x}, F.On a d x → ∃ u v, N.Retains a d u v ∧ Y.On u v x

theorem select (N : Narrow r w R W) (Y : Mosaic D R W) : ∃ F, N.CutOut Y F := by
  choose P l r' o s t using N.path Y
  have un (a d : Cell r w) (h : a.Next d) (e j : Cell r w) (k : e.Next j) (x : State V)
      (u : Occupies (P a d h) (a = d) x) (v : Occupies (P e j k) (e = j) x) :
      a = e ∧ d = j := by
    obtain ⟨_,_,i,m⟩ := t _ _ h x u
    obtain ⟨_,_,j,n⟩ := t _ _ k x v
    obtain ⟨rfl,rfl,_⟩ := m.unique n rfl
    exact i.unique j
  refine ⟨⟨Y.recv ∘ N.put,Y.send ∘ N.put,P,l,r',?_,un⟩,
    fun _ ↦ rfl,fun _ ↦ rfl,o,?_⟩
  · exact fun _ _ h _ _ k _ u v ↦ (s _ _ h _ u).ne (s _ _ k _ v)
  rintro _ _ _ ⟨h,u⟩
  exact t _ _ h _ u

theorem CutOut.arc (p : N.CutOut Y F) (v : F.Arc x y) : Y.Arc x y := by
  obtain ⟨a,d,h,e⟩ := v
  obtain ⟨u,v,_,t,e⟩ := p.arcs a d h x y e
  exact ⟨u,v,t,e⟩

theorem Retains.col (p : N.Retains a d u v) (q : a.2 = d.2) :
    u = N.put a ∧ v = N.put d := by
  rcases p with ⟨_,r⟩|⟨_,r⟩|⟨i,_⟩
  · exact r
  · exact r
  exact (i.ne (Prod.ext i.1 q)).elim

theorem CutOut.column (p : N.CutOut Y F) (j : Fin w) : F.column j ⊆ Y.column (N.col j) := by
  rintro _ ⟨a,ha,d,hd,x,m,rfl⟩
  obtain ⟨u,v,k,z⟩ := p.tiles m
  change a.2 = j at ha
  change d.2 = j at hd
  obtain ⟨rfl,rfl⟩ := k.col (ha.trans hd.symm)
  exact z.inside (congrArg N.col ha) (congrArg N.col hd)

end Narrow
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
