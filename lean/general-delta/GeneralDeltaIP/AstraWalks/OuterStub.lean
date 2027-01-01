import GeneralDeltaIP.AstraWalks.OuterJourney

/-! # The outer half of a link and the intact port -/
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

variable [AddCommGroup G] {χ : AddChar G ℂ} {g g' : G}


structure Routing (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (X : Finset (Site V O)) (l τ υ : ℕ) : Prop where
  name : Matches N K J
  blank : F.Blank (N.cost γ)
  box : O.Proper l τ υ
  margin : 2*(X.card+1)+1 ≤ l
  upper : l ≤ τ
  lower : l ≤ υ

namespace Routing
variable (cfg : Routing N K J γ X l τ υ)
include cfg

theorem ord : O.first ≤ O.last := by have := cfg.box.1; have := cfg.margin;omega

theorem room : 2*(X.toLeft.card+1)+1 ≤ l := by have := cfg.margin;have := old_bound X;omega

theorem step (e : Crawl F.graph (grounds F O X.toLeft) x y) :
    Walk N K J γ X (old x) (old y) 0 := viaFence cfg.name cfg.ord cfg.blank e

theorem departOut (h : intact F X p.1.val) (b : p.2 = true) :
    Walk N K J γ X (depart p) (old (F.recv (K p).low)) 0 := by
  have a := stubTravel cfg.name cfg.ord cfg.blank (p := p) h
  rw [show stub K p = _ from ite_eq_left b,(K p).finish] at a
  have e : Sum.inr (p,true) ∈ exterior N K J := ⟨trivial,b⟩
  have t : (J.dart (.inr (p,true))).Goes (depart p) (old (K p).rear.start) :=
    .inl ⟨ite_eq_left b,congrArg old (cfg.name p).2.2.symm⟩
  have v : (depart p).1 ∉ X := by rw [depart,ite_eq_left b];exact h.pin
  have z : Walk N K J γ X (depart p) (old (K p).rear.start) 0 :=
    Journey.single v e t a.start
  simpa using z.trans a

theorem enterIn (h : intact F X p.1.val) (b : p.2 = false) :
    Walk N K J γ X (old (F.send (K p).up)) (mate (depart p)) 0 := by
  have a := stubTravel cfg.name cfg.ord cfg.blank (p := p) h
  rw [show stub K p = _ from ite_eq_right (by simp [b]),(K p).start] at a
  have e : Sum.inr (p,false) ∈ exterior N K J := ⟨trivial,b⟩
  have d : mate (depart p) = pin (V := V) p := by simp [depart,b,mate_twice]
  have t : (J.dart (.inr (p,false))).Goes (old (K p).front.finish) (mate (depart p)) :=
    .inl ⟨congrArg old (cfg.name p).2.1.symm,d⟩
  have v : (mate (depart p)).1 ∉ X := by rw [d];exact h.pin
  have z : Walk N K J γ X (old (K p).front.finish) (mate (depart p)) 0 :=
    Journey.single a.finish e t v
  simpa using a.trans z

end Routing
end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
