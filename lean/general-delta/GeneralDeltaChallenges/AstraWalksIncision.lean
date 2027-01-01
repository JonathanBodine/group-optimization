import GeneralDeltaChallenges.AstraWalksSplitPorts
import GeneralDeltaChallenges.AstraWalksAlternating

/-! # Appendix J. Cutting at a box

A cut specifies two nonempty paths per vertical link. The selected arc goes
from the last state of the first path to the first state of the second.
It is named in the same multigraph as the rest of the fence. Port indices
carry their column and a bit, true for outputs (A) and false for inputs (B).
Graphs keep unused vertices isolated. Travel in the exterior uses exactly
the free edges and stubs. The directed return network uses the box grid
and the inner portions of the links.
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

variable {O : Box r w} {N : Named f D} {τ υ : ℕ}


abbrev Column (O : Box r w) := {j : Fin w // j.val ∈ O.cols 0}
abbrev Port (O : Box r w) := Column O × Bool
abbrev Site (V : Type) (O : Box r w) := Node V (Port O)

structure Pieces (F : Mosaic D r w) (O : Box r w) (p : Port O) where
  up : Cell r w
  low : Cell r w
  down : up.Down low
  col : up.2 = p.1.val
  boundary : if p.2 then up.1 = O.last else low.1 = O.first
  front : DirPath D
  rear : DirPath D
  joint : D.Adj front.finish rear.start
  split : front.verts ++ rear.verts = (F.path up low (.inr (.inr down))).verts

abbrev Cut (F : Mosaic D r w) (O : Box r w) := ∀ p : Port O, Pieces F O p

def Matches (N : Named f D) (K : Cut F O) (J : Split f (Port O)) :=
  ∀ p, J.pick p = N.edge (K p).joint ∧ J.src p = (K p).front.finish ∧ J.dst p = (K p).rear.start

def retained (O : Box r w) (F : Mosaic D r w) (e : Dart V) :=
  e.tail.1 ∉ O.forbidden F ∧ e.head.1 ∉ O.forbidden F

def marked (N : Named f D) (arc : State V → State V → Prop) (i : I) :=
  ∃ x y, arc x y ∧ ∃ h : D.Adj x y, N.edge h = i

def boxArc (F : Mosaic D r w) (O : Box r w) (x y : State V) :=
  F.Arc x y ∧ x.1 ∈ O.vertices F ∧ y.1 ∈ O.vertices F

def stub (K : Cut F O) (p : Port O) :=
  if p.2 then (K p).rear else (K p).front

def leg (K : Cut F O) (p : Port O) :=
  if p.2 then (K p).front else (K p).rear

def Hat (N : Named f D) (K : Cut F O) (J : Split f (Port O)) : Set (Edge I (Port O)) :=
  {d | match d with
    | .inl i => (∀ p, J.pick p ≠ i) ∧
      (retained O F (f i) ∨ marked N (boxArc F O) i ∨
        ∃ p, marked N (stub K p).toDirWalk.HasArc i ∨ marked N (leg K p).toDirWalk.HasArc i)
    | .inr _ => True}

def exterior (N : Named f D) (K : Cut F O) (J : Split f (Port O)) : Set (Edge I (Port O)) :=
  {d | d ∈ Hat N K J ∧ match d with
    | .inl i => retained O F (f i) ∨ ∃ p, marked N (stub K p).toDirWalk.HasArc i
    | .inr (p,t) => p.2 = t}

def network (K : Cut F O) : Digraph (State (Site V O)) where
  Adj a b :=
    (∃ x y, a = old x ∧ b = old y ∧
      (boxArc F O x y ∨ ∃ p, (leg K p).toDirWalk.HasArc x y)) ∨
    (∃ p : Port O, p.2 = true ∧ a = old (K p).front.finish ∧ b = pin p) ∨
    (∃ p : Port O, p.2 = false ∧ a = pin p ∧ b = old (K p).rear.start)

def routePorts (K : Cut F O) (n : ℕ) :=
  ∀ ν ≤ n, ∀ (inputs outputs : Fin ν ↪ Column O),
    ∃ L : Linkage (network K) ν,
      (∀ i, (L.paths i).start ∈ Set.range (fun j ↦ pin (inputs j,false))) ∧
      (∀ i, (L.paths i).finish ∈ Set.range (fun j ↦ pin (outputs j,true)))

def depart (p : Port O) : State (Site V O) := if p.2 then pin p else mate (pin p)

def intact (F : Mosaic D r w) (X : Finset (Site V O)) (j : Fin w) :=
  (∀ v ∈ F.column j, Sum.inl v ∉ X) ∧ (∀ p : Port O, p.1.val = j → Sum.inr p ∉ X)

def trip [AddCommGroup G] (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (X : Finset (Site V O)) (a b : Bool) (g : G) :=
  ∃ p q : Port O, p.2 = a ∧ q.2 = b ∧ intact F X p.1.val ∧ intact F X q.1.val ∧
    Journey J.dart (gain γ) (exterior N K J) (X : Set (Site V O))ᶜ (depart p) (mate (depart q)) g

def detects [AddCommGroup G] (N : Named f D) (K : Cut F O) (J : Split f (Port O)) (γ : I → G)
    (b : ℕ) :=
  ∀ X : Finset (Site V O), X.card ≤ b →
    let W := trip N K J γ X
    (∃ g, W true true g) ∧ (∃ g, W false false g) ∧
      ∀ χ : AddChar G ℂ, χ ≠ 1 →
        (∃ g, W true false g ∧ χ g ≠ 1) ∨
        ∃ g h, W true true g ∧ W false false h ∧ χ (g+h) ≠ 1

def ReturnNetwork : Prop :=
  ∀ {V I G : Type} [Fintype V] [Fintype I] [Fintype G] [AddCommGroup G]
    (f : I → Dart V) (γ : I → G) (Ω : Finset V → Finset (State V)) (b : ℕ),
    let g := Fintype.card G
    let l := marginSize g b
    let P := budget g (faults b)
    2 ≤ g → Family f γ Ω P →
    ∀ {D : Digraph (State V)} (N : Named f D) {r w τ υ : ℕ}
      (F : Mosaic D r w) (pos : 0 < r) (B : Fin (boxCount g b) → Box r w),
      l ≤ τ → l ≤ υ → F.Blank (N.cost γ) → F.nailProperty Ω τ υ P →
      Separated B l τ υ → (∀ i, Usable F pos f (B i) (faults b)) →
      ∃ i, Nonempty (Cut F (B i)) ∧
        ∀ K : Cut F (B i), ∃ J, Matches N K J ∧
          (∀ S : Finset (Edge I (Port (B i))), (S : Set _) ⊆ Hat N K J → J.legal S) ∧
          Contracts J γ ∧ routePorts K (demand g) ∧ detects N K J γ b

end Cuts
end GroupOptimization.GeneralDeltaIP.AstraWalks.Returns
