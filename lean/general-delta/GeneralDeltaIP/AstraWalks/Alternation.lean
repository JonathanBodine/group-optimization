import GeneralDeltaIP.AstraWalks.Objects
import GeneralDeltaIP.AstraWalks.Dictionary

/-! # Objects reachable by alternating along the chosen transitions -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
open GeneralDeltaIP.Flow Signs DirectedPaths Finset Relation
open scoped Classical

variable {V I P : Type} {f : I → Dart V} {p : P → State V}
  {x y z : Node I P} {s : State V} {a b : Place V I P}
  {L : List (Node I P)} {W : List (Place V I P)} {i j : P}

open Equality Wick Pairings Matrix
variable {G : Type} [AddCommGroup G] {γ : Node I P → G} {χ : AddChar G ℂ}
variable {e : Transition f p} {S : Finset (Link f p)} {F : Finset P}
  {A : Finset (I ⊕ P)} {u : I ⊕ P}

def chosen (S : Finset (Link f p)) (x y : Node I P) :=
  ∃ e : Transition f p, Sum.inl e ∈ S ∧
    (x = e.val.1 ∧ mate y = e.val.2 ∨ x = e.val.2 ∧ mate y = e.val.1)

def seen (S : Finset (Link f p)) (i : P) := ReflTransGen (chosen S) (source i)

def marked (S : Finset (Link f p)) (i : P) (u : I ⊕ P) :=
  ∃ x, x.1 = u ∧ seen S i x

theorem chosen_step (h : chosen S x y) : (steps f p).Adj x y := by
  obtain ⟨e,_,a⟩ := h
  obtain ⟨v,l,r⟩ := e.property.2
  rcases a with ⟨rfl,m⟩|⟨rfl,m⟩
  · exact ⟨(v,false),l,by rw [m,r]⟩
  exact ⟨(v,true),r,by rw [m,l]⟩

theorem source_only (h : seen S i (source j)) : i = j := by
  cases h with
  | refl => rfl
  | tail _ a =>
    obtain ⟨s,_,u⟩ := chosen_step a
    simp [source,mate,spot] at u

theorem choice (h : marked S i x.1) : seen S i x ∨ seen S i (mate x) := by
  obtain ⟨y,m,t⟩ := h
  have d : y = x ∨ y = mate x := by
    rcases y with ⟨y,b⟩; rcases x with ⟨x,c⟩
    obtain rfl : y = x := m
    cases b <;> cases c <;> simp [mate]
  exact d.elim (fun e ↦ Or.inl (e ▸ t)) (fun e ↦ Or.inr (e ▸ t))

variable [Fintype I] [Fintype P]

theorem marked_next (h : S ∈ links f p F) (m : Sum.inl e ∈ S)
    (dir : x = e.val.1 ∧ y = e.val.2 ∨ x = e.val.2 ∧ y = e.val.1)
    (a : marked S i x.1) : marked S i y.1 := by
  rcases choice a with u|u
  · exact ⟨mate y,rfl,ReflTransGen.tail u ⟨e,m,by rwa [mate_twice]⟩⟩
  have ex : x ∈ pair f p (.inl e) :=
    transMem.mpr (dir.imp And.left And.left)
  have n : source i ≠ mate x := by
    intro z
    have v : x = leaf i := by rw [← mate_twice x,← z]; rfl
    obtain ⟨s,w⟩ := transitionEnd ex
    simp [v,spot,leaf] at w
  obtain ⟨z,t,d,k,w⟩ := (ReflTransGen.cases_tail u).resolve_left n.symm
  rw [mate_twice] at w
  have dx : x ∈ pair f p (.inl d) := transMem.mpr (w.elim
    (fun r ↦ Or.inr r.2) (fun r ↦ Or.inl r.2))
  obtain rfl : d = e := Sum.inl.inj ((matched h).unique k m dx ex)
  have eq : y = z := by grind
  exact ⟨z,congrArg Prod.fst eq.symm,t⟩

theorem same (h : S ∈ links f p F) (a : Link f p) (m : a ∈ S) :
    marked S i (first f p a).1 ↔ marked S i (second f p a).1 := by
  cases a with
  | inr => rfl
  | inl e =>
    change marked S i e.val.1.1 ↔ marked S i e.val.2.1
    exact ⟨marked_next (x := e.val.1) (y := e.val.2) h m (.inl ⟨rfl,rfl⟩),
      marked_next (x := e.val.2) (y := e.val.1) h m (.inr ⟨rfl,rfl⟩)⟩

end GroupOptimization.GeneralDeltaIP.AstraWalks.Ports
