import GeneralDeltaIP.Paper6.PackingMenuCode

/-! # Reading the vertex-incidence column of a packed item -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking

open Finset Stable GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


open WalkLP

def see {n} (I : Item (Fin n)) (v : Fin n) (x y : Fin (states n).n) :=
  ((states n).e x,(states n).e y) ∈ I.path ∧
    (((states n).e x).1 = v ∨ (I.cycle = false ∧ ((states n).e y).1 = v))

theorem visits_iff {n} (I : Item (Fin n)) (v : Fin n) :
    I.visits v ↔ ∃ x y, see I v x y := by
  constructor
  · rintro ⟨⟨a,b⟩,e,h⟩
    obtain ⟨x,rfl⟩ := (states n).e.surjective a
    obtain ⟨y,rfl⟩ := (states n).e.surjective b
    exact ⟨x,y,e,h⟩
  rintro ⟨x,y,e,h⟩
  exact ⟨_,e,h⟩

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Stable.Graph (Fin (n i))} {w : ∀ i, Fin (n i) → ℤ}
    {Z : ∀ i, WalkLP.Solution (Fin (n i))}
    {I : ∀ i, Item (Fin (n i))} {v : ∀ i, Fin (n i)}
    {x y : ∀ i, Fin (states (n i)).n}

private theorem sameDecision {P : Prop} {a b : Decidable P} :
    Value.bit (@decide P a) = Value.bit (@decide P b) := by
  rw [Subsingleton.elim a b]

theorem seeCode (size : SP E (fun i ↦ .idx (n i)))
    (item : SP E (fun i ↦ (I i).encode (vertices (n i))))
    (u : SP E (fun i ↦ .idx (v i).val)) (a : SP E (fun i ↦ .idx (x i).val))
    (b : SP E (fun i ↦ .idx (y i).val)) :
    SP E (fun i ↦ .bit (decide (see (I i) (v i) (x i) (y i)))) := by
  have e := (item.snd.get (i := x) a).get (i := y) b
  have l := (nodeParts size (atKey (fun i ↦ states (n i)) (j := x) a)).1
  have r := (nodeParts size (atKey (fun i ↦ states (n i)) (j := y) b)).1
  have c := item.fst.holds.neg.iff (B := fun i ↦ (I i).cycle = false) fun i ↦ by simp
  have p : SP E (fun i ↦ .bit (decide (((states (n i)).e (x i),(states (n i)).e (y i)) ∈
      (I i).path))) := e.congr fun _ ↦ sameDecision
  refine (p.conj ((l.eqFin u).disj (c.conj (r.eqFin u)))).iff fun _ ↦ Iff.rfl

theorem visitsCode (size : SP E (fun i ↦ .idx (n i)))
    (item : SP E (fun i ↦ (I i).encode (vertices (n i))))
    (u : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .bit (decide ((I i).visits (v i)))) := by
  have m := statesCount size
  refine (m.any (R := fun i x ↦ ∃ y, see (I i) (v i) x y) ?_).iff fun i ↦ (visits_iff _ _).symm
  intro F l a
  refine ((m.pull l).any (R := fun i y ↦ see (I i.1) (v i.1) i.2 y) ?_).iff fun _ ↦ Iff.rfl
  intro H r b
  exact seeCode (E := H) (n := fun i ↦ n i.1.1) (I := fun i ↦ I i.1.1)
    (v := fun i ↦ v i.1.1) (x := fun i ↦ i.1.2) (y := fun i ↦ i.2)
    (size.pull (r.trans l)) (item.pull (r.trans l)) (u.pull (r.trans l)) (a.pull r) b

end GroupOptimization.GeneralDeltaIP.Paper.S6.OddPacking
