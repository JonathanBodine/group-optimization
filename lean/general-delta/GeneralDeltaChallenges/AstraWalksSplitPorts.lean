import GeneralDeltaChallenges.AstraWalksJourney

/-! # Subdividing distinct signed edges at labelled ports

The old edges are indexed by I and the new halves by P × Bool. The permitted
sets omit the unsplit copies of the chosen edges. The state at a port in
the forward reading has sign −1. An unbalanced cycle is represented by
its minimally non-switchable set of edges.
-/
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


abbrev Node (V P : Type) := V ⊕ P
abbrev Edge (I P : Type) := I ⊕ (P × Bool)

def old (x : State V) : State (Node V P) := (.inl x.1,x.2)
def pin (o : P) : State (Node V P) := (.inr o,false)

structure Split (f : I → Dart V) (P : Type) where
  pick : P ↪ I
  src : P → State V
  dst : P → State V
  goes : ∀ p, (f (pick p)).Goes (src p) (dst p)

namespace Split
variable (J : Split f P)

def dart : Edge I P → Dart (Node V P)
  | .inl i => ⟨old (f i).tail,old (f i).head,fun h ↦ (f i).diff (Sum.inl.inj h)⟩
  | .inr (p,false) => ⟨old (J.src p),pin p,by simp [old,pin]⟩
  | .inr (p,true) => ⟨pin p,old (J.dst p),by simp [old,pin]⟩

def legal (S : Finset (Edge I P)) := ∀ p, Sum.inl (J.pick p) ∉ S

def origin : Edge I P → I
  | .inl i => i
  | .inr (p,_) => J.pick p

def shrink [Fintype P] (S : Finset (Edge I P)) :=
  S.toLeft ∪ (univ.filter (fun p ↦ Sum.inr (p,false) ∈ S ∧ Sum.inr (p,true) ∈ S)).image J.pick

def paired (S : Finset (Edge I P)) := ∀ p, Sum.inr (p,false) ∈ S ↔ Sum.inr (p,true) ∈ S

end Split

def gain [Zero G] (γ : I → G) : Edge I P → G
  | .inl i => γ i
  | .inr _ => 0

def circuit (f : I → Dart V) (S : Finset I) :=
  Negative f S ∧ ∀ T ⊆ S, Negative f T → T = S

def Contracts [Fintype P] [AddCommGroup G] (J : Split f P) (γ : I → G) :=
  ∀ S : Finset (Edge I P), J.legal S →
    (Word J.dart S → Split.paired S ∧ Word f (J.shrink S) ∧
      ∑ i ∈ J.shrink S, γ i = ∑ i ∈ S, gain γ i) ∧
    (circuit J.dart S → Split.paired S ∧ circuit f (J.shrink S)) ∧
    (Negative J.dart S → Negative f (J.shrink S)) ∧
    ∀ v ∈ vertices f (J.shrink S), Sum.inl v ∈ vertices J.dart S

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
