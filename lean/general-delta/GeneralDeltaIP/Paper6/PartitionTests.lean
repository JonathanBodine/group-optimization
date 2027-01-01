import GeneralDeltaIP.Paper6.PartitionList

/-! # Testing a candidate shore and choosing a class to merge into -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions

open Finset Matrix Function Binary Block
open GroupSFM GroupSFM.Machine BinaryCode RecoverRegular
open scoped Classical

variable {n m d : ℕ} {U : Space n} {K S X : Finset (Fin n)} {p q : Fin n → Fin n}
  {B C : Mat n} {b : Bool}

def start (p : Fin n → Fin n) (S : Finset (Fin n)) (x : Fin n) :=
  x ∈ S ∧ ∃ y ∈ S, p x ≠ p y

def allowed (K : Finset (Fin n)) (b : Bool) (q : Fin n → Fin n) (S : Finset (Fin n)) :=
  if b then Disjoint (↑K : Set (Fin n)) (↑S) ∧ Triple q (↑S) else One (↑K : Set (Fin n)) (↑S)

def passes (K : Finset (Fin n)) (b : Bool) (q p : Fin n → Fin n) (S : Finset (Fin n)) :=
  allowed K b q S ∧ ∃ x, start p S x

variable {Ω : Type} {E : Env Ω} {N : Ω → ℕ}
  {P Q : ∀ i, Fin (N i) → Fin (N i)} {A H : ∀ i, Mat (N i)}
  {J D : ∀ i, Finset (Fin (N i))} {x y : ∀ i, Fin (N i)}

theorem inMask {R : ∀ i, Fin (N i) → Prop} [∀ i, DecidablePred (R i)]
    (s : SP E (fun i ↦ .mask (D i)))
    (body : ∀ (F : Env (Steps N)), Machine.Lift F E Sigma.fst →
      SP F (fun i ↦ .idx i.2.val) → SP F (fun i ↦ .bit (decide (R i.1 i.2)))) :
    SP E (fun i ↦ .bit (decide (∃ j ∈ D i, R i j))) :=
  s.len.any (R := fun i j ↦ j ∈ D i ∧ R i j) fun F l a ↦
    ((s.pull l).mem a).conj (body F l a)

theorem startCode (part : SP E (fun i ↦ classes (P i))) (masks : SP E (fun i ↦ .mask (D i)))
    (a : SP E (fun i ↦ .idx (x i).val)) :
    SP E (fun i ↦ .bit (decide (start (P i) (D i) (x i)))) := by
  have h := inMask (R := fun i y ↦ P i (x i) ≠ P i y) masks fun _ l a' ↦
    ((classCode (part.pull l) (a.pull l) a').neg.congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl))
  exact ((masks.mem a).conj h).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem tripleCode (part : SP E (fun i ↦ classes (P i))) (masks : SP E (fun i ↦ .mask (D i))) :
    SP E (fun i ↦ .bit (decide (Triple (P i) (↑(D i))))) := by
  refine (inMask (R := fun i x ↦ ∃ y ∈ D i, ∃ z ∈ D i, P i x ≠ P i y ∧
    P i x ≠ P i z ∧ P i y ≠ P i z) masks ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro _ l a
  refine (inMask (N := fun i : Steps N ↦ N i.1) (R := fun i y ↦ ∃ z ∈ D i.1, P i.1 i.2 ≠ P i.1 y ∧
    P i.1 i.2 ≠ P i.1 z ∧ P i.1 y ≠ P i.1 z) (masks.pull l) ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro _ t b
  refine (inMask (N := fun i : Steps (fun i : Steps N ↦ N i.1) ↦ N i.1.1)
    (R := fun i z ↦ P i.1.1 i.1.2 ≠ P i.1.1 i.2 ∧
    P i.1.1 i.1.2 ≠ P i.1.1 z ∧ P i.1.1 i.2 ≠ P i.1.1 z)
    (masks.pull (t.trans l)) ?_).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  intro _ r c
  have p := part.pull (r.trans (t.trans l))
  have u := a.pull (r.trans t)
  have v := b.pull r
  exact ((classCode p u v).neg.conj ((classCode p u c).neg.conj (classCode p v c).neg)).congr
    fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

theorem oneCode (marks : SP E (fun i ↦ .mask (J i))) (masks : SP E (fun i ↦ .mask (D i))) :
    SP E (fun i ↦ .bit (decide (One (↑(J i) : Set (Fin (N i))) (↑(D i))))) := by
  have inter : SP E (fun i ↦ .mask (J i ∩ D i)) := by
    refine masks.len.mask fun _ l j ↦ ?_
    exact (((marks.pull l).mem j).conj ((masks.pull l).mem j)).iff fun _ ↦ mem_inter.symm
  refine (inter.card.le (Run.const E 1)).iff fun i ↦ ?_
  rw [Finset.card_le_one]
  simp only [mem_inter]
  rfl

theorem outsideCode (marks : SP E (fun i ↦ .mask (J i))) (masks : SP E (fun i ↦ .mask (D i))) :
    SP E (fun i ↦ .bit (decide (Disjoint (↑(J i) : Set (Fin (N i))) (↑(D i))))) := by
  have hit : SP E (fun i ↦ .bit (decide (∃ z, z ∈ J i ∧ z ∈ D i))) :=
    masks.len.any fun _ l a ↦ ((marks.pull l).mem a).conj ((masks.pull l).mem a)
  exact hit.neg.iff fun i ↦ by simp [Set.disjoint_left]

theorem passesCode (b : Bool) (marks : SP E (fun i ↦ .mask (J i)))
    (base : SP E (fun i ↦ classes (Q i))) (part : SP E (fun i ↦ classes (P i)))
    (masks : SP E (fun i ↦ .mask (D i))) :
    SP E (fun i ↦ .bit (decide (passes (J i) b (Q i) (P i) (D i)))) := by
  have h := part.len.any (R := fun i ↦ start (P i) (D i))
    fun _ l a ↦ startCode (part.pull l) (masks.pull l) a
  cases b
  · exact ((oneCode marks masks).conj h).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  exact (((outsideCode marks masks).conj (tripleCode base masks)).conj h).congr fun _ ↦ congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Partitions
