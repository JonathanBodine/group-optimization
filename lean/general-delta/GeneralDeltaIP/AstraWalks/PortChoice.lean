import GeneralDeltaIP.AstraWalks.PieceSites
import GeneralDeltaIP.AstraWalks.TightGraph

/-! # Every nontrivial link admits a cut, and all cuts have distinct edge names -/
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


theorem makePieces (F : Mosaic D r w) (O : Box r w) (p : Port O)
    (a d : Cell r w) (n : a.Down d) (c : a.2 = p.1.val)
    (m : if p.2 then a.1 = O.last else d.1 = O.first) : Nonempty (Pieces F O p) := by
  let P := F.path a d (.inr (.inr n))
  have h : P.start ≠ P.finish := by
    have g : P.start = F.send a := (F.start _ _ _).trans (ite_eq_right n.ne)
    have z : P.finish = F.recv d := (F.stop _ _ _).trans (ite_eq_right n.ne)
    rw [g,z]
    intro e
    exact n.ne ((F.sent a).unique (F.receive d) (congrArg Prod.fst e)).1
  have z := P.chain
  have y := P.nodup
  generalize eq : P.verts = L at y z
  cases L with
  | nil => exact (P.nonempty eq).elim
  | cons x L =>
    cases L with
    | nil => exact (h (by simp [DirPath.start,DirPath.finish,DirWalk.start,DirWalk.finish,eq])).elim
    | cons t ts =>
      obtain ⟨u,v⟩ := List.isChain_cons_cons.mp z
      exact ⟨⟨a,d,n,c,m,⟨⟨[x],by simp,by simp⟩,by simp⟩,⟨⟨t::ts,by simp,v⟩,
        (List.nodup_cons.mp y).2⟩,u,eq.symm⟩⟩

theorem choice (F : Mosaic D r w) (h : O.Proper l τ υ) (hl : 0 < l) : Nonempty (Cut F O) := by
  unfold Box.Proper at h
  constructor
  intro p
  apply Classical.choice
  by_cases k : p.2 = true
  · exact makePieces F O p (O.last,p.1.val) (⟨O.last.val+1,by omega⟩,p.1.val)
      ⟨rfl,rfl⟩ rfl (by simp [k])
  exact makePieces F O p (⟨O.first.val-1,by omega⟩,p.1.val) (O.first,p.1.val)
    ⟨by dsimp only; omega,rfl⟩ rfl (by simp [k])

theorem Pieces.model (H : Pieces F O p) (m : H.path.toDirWalk.HasArc x y) :
    F.Arc x y := ⟨H.up,H.low,_,m⟩

theorem Pieces.eqPort (H : Pieces F O p) (L : Pieces F O q) (h : O.first ≤ O.last)
    (a : H.path.toDirWalk.HasArc x y) (b : L.path.toDirWalk.HasArc x y) : p = q := by
  have eq : H.up = L.up := by
    rcases H.tailCell a with m|m <;> rcases L.tailCell b with n|n <;> exact (m.unique n rfl).1
  refine Prod.ext (Subtype.ext (H.col.symm.trans ((congrArg Prod.snd eq).trans L.col))) ?_
  have u := H.boundary
  have v := L.boundary
  have i := H.down.1
  have j := L.down.1
  rw [eq] at u i
  cases e : p.2 <;> cases z : q.2 <;> simp only [e,z,↓reduceIte,Bool.false_eq_true] at u v ⊢ <;> omega

theorem nameCut (N : Named f D) (K : Cut F O) (h : O.first ≤ O.last) :
    ∃ J, Matches N K J := by
  have inj : Function.Injective (fun p ↦ N.edge (K p).joint) := by
    intro p q eq
    have a := (K p).model (K p).jointArc
    have b := (K q).model (K q).jointArc
    obtain ⟨x,y⟩ := Mosaic.same N a b eq
    apply (K p).eqPort (K q) h (K p).jointArc
    rw [x,y]
    exact (K q).jointArc
  exact ⟨⟨⟨_,inj⟩,fun p ↦ (K p).front.finish,fun p ↦ (K p).rear.start,
    fun p ↦ N.valid (K p).joint⟩,fun _ ↦ ⟨rfl,rfl,rfl⟩⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
