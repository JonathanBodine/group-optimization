import GeneralDeltaChallenges.AstraWalksIncision
import GeneralDeltaIP.AstraWalks.Crawl
import GeneralDeltaIP.AstraWalks.Thinning

/-! # The positions and labels of the chosen arcs -/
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

namespace Cuts
open Trails
variable {P : Type} {o : P} {t : Bool}

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}

variable {K : Cut F O} {J : Split f (Port O)} {p q : Port O}


namespace Pieces
variable (H : Pieces F O p)

abbrev path := F.path H.up H.low (.inr (.inr H.down))

theorem bottom : H.low.2 = p.1.val := H.down.2.symm.trans H.col

theorem start : H.front.start = F.send H.up := by
  have g : H.front.start = H.path.start := by
    simp only [DirPath.start,DirWalk.start,path,← H.split,List.head_append_of_ne_nil H.front.nonempty]
  exact g.trans ((F.start _ _ _).trans (ite_eq_right H.down.ne))

theorem finish : H.rear.finish = F.recv H.low := by
  have g : H.rear.finish = H.path.finish := by
    simp only [DirPath.finish,DirWalk.finish,path,← H.split,
      List.getLast_append_of_ne_nil _ H.rear.nonempty]
  exact g.trans ((F.stop _ _ _).trans (ite_eq_right H.down.ne))

theorem frontSub : H.front.IsSubpath H.path := by
  change H.front.verts <:+: H.path.verts
  rw [path,← H.split]
  exact ⟨[],H.rear.verts,rfl⟩

theorem rearSub : H.rear.IsSubpath H.path := by
  change H.rear.verts <:+: H.path.verts
  rw [path,← H.split]
  exact ⟨H.front.verts,[],by simp⟩

theorem jointArc : H.path.toDirWalk.HasArc H.front.finish H.rear.start := by
  have c : (H.front.verts ++ H.rear.verts).IsChain H.path.toDirWalk.HasArc := by
    rw [H.split]
    exact chain_of_arcs fun _ _ h ↦ h
  have u := (List.isChain_append.mp c).2.2
  exact u _ (List.getLast?_eq_some_getLast H.front.nonempty) _
    (List.head?_eq_some_head H.rear.nonempty)

theorem separate : H.front.verts.Disjoint H.rear.verts :=
  by
    have h : (H.front.verts ++ H.rear.verts).Nodup := by rw [H.split]; exact H.path.nodup
    exact fun {_} a b ↦ (List.nodup_append.mp h).2.2 _ a _ b rfl

theorem tailCell (m : H.path.toDirWalk.HasArc x y) :
    F.On H.up H.up x ∨ F.On H.up H.low x := by
  have n : x ≠ H.path.finish := by
    obtain ⟨i,t,e⟩ := List.mem_iff_getElem.mp m
    change i < (H.path.verts.zip H.path.verts.tail).length at t
    simp only [List.length_zip,List.length_tail,lt_min_iff] at t
    simp only [List.getElem_zip,Prod.mk.injEq] at e
    rw [← e.1,DirPath.finish,DirWalk.finish,List.getLast_eq_getElem]
    exact fun h ↦ (show i ≠ H.path.verts.length-1 by omega) (H.path.nodup.getElem_inj_iff.mp h)
  by_cases e : x = H.path.start
  · rw [e,show H.path.start = F.send H.up from (F.start _ _ _).trans (ite_eq_right H.down.ne)]
    exact .inl (F.sent _)
  exact .inr ⟨_,(is_arc m).2.1,.inr ⟨e,n⟩⟩

theorem headCell (m : H.path.toDirWalk.HasArc x y) :
    F.On H.low H.low y ∨ F.On H.up H.low y := by
  have n : y ≠ H.path.start := by
    obtain ⟨i,t,e⟩ := List.mem_iff_getElem.mp m
    change i < (H.path.verts.zip H.path.verts.tail).length at t
    simp only [List.length_zip,List.length_tail,lt_min_iff] at t
    simp only [List.getElem_zip,List.getElem_tail,Prod.mk.injEq] at e
    rw [← e.2,DirPath.start,DirWalk.start,List.head_eq_getElem]
    exact fun h ↦ (show i+1 ≠ 0 by omega) (H.path.nodup.getElem_inj_iff.mp h)
  by_cases e : y = H.path.finish
  · rw [e,show H.path.finish = F.recv H.low from (F.stop _ _ _).trans (ite_eq_right H.down.ne)]
    exact .inl (F.receive _)
  exact .inr ⟨_,(is_arc m).2.2,.inr ⟨n,e⟩⟩

theorem path_col (e : x ∈ H.path.verts) : x.1 ∈ F.column p.1.val :=
  Mosaic.path_mem e H.col H.bottom

end Pieces
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
