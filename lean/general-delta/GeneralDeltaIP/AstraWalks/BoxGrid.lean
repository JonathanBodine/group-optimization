import GeneralDeltaIP.AstraWalks.PortColumn
import GeneralDeltaIP.AstraWalks.Turn

/-! # Reachability in the return network -/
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

variable {X : Finset (Site V O)} {j k : Fin w} {i t : Fin r}



theorem upInner (K : Cut F O)
    (h : Crawl F.graph (O.vertices F ∩ (X.toLeft : Set V)ᶜ) x y) :
    Crawl (network K) (X : Set _)ᶜ (old x) (old y) := by
  obtain ⟨a,p⟩ := h
  have g {x : State V} (m : x.1 ∈ (X.toLeft : Set V)ᶜ) : (old (P := Port O) x).1 ∉ X := by
    intro u
    exact m (by simpa [old] using u)
  induction p with
  | refl => exact .refl (g a.2)
  | @tail v z p e ih =>
    have m : v.1 ∈ O.vertices F := (Crawl.end_mem (D := F.graph)
      (A := O.vertices F ∩ (X.toLeft : Set V)ᶜ) ⟨a,p⟩).1
    exact ⟨ih.1,ih.2.tail ⟨Or.inl ⟨v,z,rfl,rfl,.inl ⟨e.1,m,e.2.1⟩⟩,g e.2.2⟩⟩

theorem legRoute (K : Cut F O) (h : intact F X p.1.val) :
    Crawl (network K) (X : Set _)ᶜ (old (leg K p).start) (old (leg K p).finish) := by
  have sub : (leg K p).IsSubpath (K p).path := by
    unfold leg
    split
    · exact (K p).frontSub
    exact (K p).rearSub
  have a (x) (m : x ∈ (leg K p).verts) : (old (P := Port O) x).1 ∉ X :=
    h.1 _ ((K p).path_col ((show (leg K p).verts <:+: (K p).path.verts from sub).subset m))
  have s : ∀ x ∈ (leg K p).verts,
      Crawl (network K) (X : Set _)ᶜ (old (leg K p).start) (old x) := by
    have c := chain_of_arcs (P := leg K p)
      (R := fun x y ↦ (network K).Adj (old x) (old y) ∧ (old (P := Port O) y).1 ∉ X)
      (fun _ _ e ↦ ⟨Or.inl ⟨_,_,rfl,rfl,.inr ⟨p,e⟩⟩,a _ (is_arc e).2.2⟩)
    exact c.induction (fun x ↦ Crawl (network K) (X : Set _)ᶜ
      (old (leg K p).start) (old x)) _ (fun _ _ e ih ↦ ⟨ih.1,ih.2.tail e⟩)
      (fun _ ↦ .refl (a _ (List.head_mem _)))
  exact s _ (List.getLast_mem _)

theorem fromInput {j : Column O} (K : Cut F O) (h : intact F X j.val) :
    Crawl (network K) (X : Set _)ᶜ (pin (j,false)) (old (F.recv (O.first,j.val))) := by
  let p : Port O := (j,false)
  have a := legRoute (p := p) K h
  rw [show leg K p = _ from ite_eq_right Bool.false_ne_true,(K p).finish,(K p).before rfl] at a
  exact ⟨h.2 p rfl,a.2.head ⟨Or.inr (.inr ⟨p,rfl,rfl,rfl⟩),a.1⟩⟩

theorem toOutput {j : Column O} (K : Cut F O) (h : intact F X j.val) :
    Crawl (network K) (X : Set _)ᶜ (old (F.send (O.last,j.val))) (pin (j,true)) := by
  let p : Port O := (j,true)
  have a := legRoute (p := p) K h
  rw [show leg K p = _ from ite_eq_left rfl,(K p).start,(K p).after rfl] at a
  exact ⟨a.1,a.2.tail ⟨Or.inr (.inl ⟨p,rfl,rfl,rfl⟩),h.2 p rfl⟩⟩

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
