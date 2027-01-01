import GeneralDeltaIP.AstraWalks.PortChoice
import GeneralDeltaIP.AstraWalks.ContractPorts

/-! # Restrictions and surviving edges of the cut -/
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


theorem permitted (N : Named f D) (K : Cut F O) (J : Split f (Port O))
    (S : Finset (Edge I (Port O))) (h : (S : Set _) ⊆ Hat N K J) : J.legal S :=
  fun p k ↦ (h k).1 p rfl

theorem Pieces.before (H : Pieces F O p) (v : p.2 = false) : H.low = (O.first,p.1.val) :=
  Prod.ext (by simpa [v] using H.boundary) H.bottom

theorem Pieces.after (H : Pieces F O p) (v : p.2 = true) : H.up = (O.last,p.1.val) :=
  Prod.ext (by simpa [v] using H.boundary) H.col

theorem Pieces.link (H : Pieces F O p) : O.link H.up H.low := by
  refine ⟨H.down,H.col.symm ▸ p.1.property,?_⟩
  cases e : p.2
  · exact .inl (by simpa [e] using H.boundary)
  exact .inr (by simpa [e] using H.boundary)

theorem Pieces.hits (H : Pieces F O p) (h : O.first ≤ O.last)
    (m : H.path.toDirWalk.HasArc x y) :
    x.1 ∈ O.forbidden F ∨ y.1 ∈ O.forbidden F := by
  have b (z) (k : F.On H.up H.low z) : z.1 ∈ O.forbidden F :=
    .inr ⟨_,_,H.link,_,k,rfl⟩
  cases e : p.2
  · rcases H.headCell m with u|u
    · have v : H.low ∈ O.inside := by
        rw [H.before e]
        exact ⟨by simp [Box.rows,h],p.1.property⟩
      exact .inr (.inl (u.inside v v))
    exact .inr (b _ u)
  rcases H.tailCell m with u|u
  · have v : H.up ∈ O.inside := by
      rw [H.after e]
      exact ⟨by simp [Box.rows,h],p.1.property⟩
    exact .inl (.inl (u.inside v v))
  exact .inl (b _ u)

theorem Matches.value [AddCommGroup G] (m : Matches N K J) (b : F.Blank (N.cost γ))
    (p : Port O) : γ (J.pick p) = 0 := by
  rw [(m p).1]
  have h := b _ _ ((K p).model (K p).jointArc)
  rwa [Named.cost,dite_eq_left (K p).joint] at h

theorem Matches.retains (m : Matches N K J) (h : O.first ≤ O.last)
    (r : retained O F (f i)) : Sum.inl i ∈ exterior N K J := by
  refine ⟨⟨?_,Or.inl r⟩,Or.inl r⟩
  intro p e
  subst i
  have z := J.goes p
  rw [(m p).2.1,(m p).2.2] at z
  have g := (K p).hits h (K p).jointArc
  rcases z with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at g
  · exact g.elim r.1 r.2
  exact g.elim r.2 r.1

theorem stubArc (K : Cut F O) (p : Port O) (e : (stub K p).toDirWalk.HasArc x y) :
    (K p).path.toDirWalk.HasArc x y := by
  unfold stub at e
  split at e
  · exact subarc (K p).rearSub e
  exact subarc (K p).frontSub e

theorem Matches.stub_edge (m : Matches N K J) (h : O.first ≤ O.last)
    (e : (stub K p).toDirWalk.HasArc x y) :
    Sum.inl (N.edge (is_arc e).1) ∈ exterior N K J := by
  have a : marked N (stub K p).toDirWalk.HasArc (N.edge (is_arc e).1) :=
    ⟨x,y,e,_,rfl⟩
  refine ⟨⟨?_,Or.inr (Or.inr ⟨p,.inl a⟩)⟩,Or.inr ⟨p,a⟩⟩
  intro q z
  rw [(m q).1] at z
  have j := (K q).jointArc
  have k := stubArc K p e
  obtain ⟨i,b⟩ := Mosaic.same N ((K q).model j) ((K p).model k) z
  have eq := (K p).eqPort (K q) h k (by rwa [← i,← b])
  subst q
  unfold stub at e
  split at e
  · exact (K p).separate (List.getLast_mem _) (i.symm ▸ (is_arc e).2.1)
  exact (K p).separate (b.symm ▸ (is_arc e).2.2) (List.head_mem _)

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
