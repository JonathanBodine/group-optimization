import GeneralDeltaIP.Paper3.WallProgramFlat

/-! # Evaluating all four types of directed diamond arc -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


def test (w : Bits (Tile n)) (u : Bits (Place n)) (p q : Place n) (e : Tile n) :=
  u p + u q = w e ∧ entry e = p ∧ exit e = q

section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

theorem addBit {a b : Ω → ZMod 2} (x : SP E fun i ↦ .bit (decide (a i ≠ 0)))
    (y : SP E fun i ↦ .bit (decide (b i ≠ 0))) :
    SP E fun i ↦ .bit (decide (a i + b i ≠ 0)) :=
  ((x.conj y.neg).disj (x.neg.conj y)).iff fun i ↦
    (by decide : ∀ x y : ZMod 2, (x ≠ 0 ∧ ¬y ≠ 0) ∨ (¬x ≠ 0 ∧ y ≠ 0) ↔ x+y ≠ 0) (a i) (b i)

theorem equalBit {a b : Ω → ZMod 2} (x : SP E fun i ↦ .bit (decide (a i ≠ 0)))
    (y : SP E fun i ↦ .bit (decide (b i ≠ 0))) :
    SP E fun i ↦ .bit (decide (a i = b i)) :=
  (addBit x y).neg.iff fun i ↦ (by decide : ∀ x y : ZMod 2, ¬x+y ≠ 0 ↔ x = y) (a i) (b i)

theorem atPoint (a : SP E fun i ↦ plane (u i))
    (f : SP E fun i ↦ .idx (p i).1.val) (g : SP E fun i ↦ .idx (p i).2.val) :
    SP E fun i ↦ .bit (decide (u i (p i) ≠ 0)) :=
  (a.get (i := fun i ↦ (p i).1) f).get (i := fun i ↦ (p i).2) g

theorem endCode {j k : ∀ i, Fin (n i)} (b c : Bool) (a : SP E fun i ↦ .idx (j i).val)
    (h : SP E fun i ↦ .idx (k i).val)
    (f : SP E fun i ↦ .idx (p i).1.val) (g : SP E fun i ↦ .idx (p i).2.val)
    (s : SP E fun i ↦ .idx (q i).1.val) (t : SP E fun i ↦ .idx (q i).2.val) :
    SP E fun i ↦ .bit (decide (entry ((j i,b),(k i,c)) = p i ∧ exit ((j i,b),(k i,c)) = q i)) := by
  have x := (Run.const E 2).mul a
  have y := (Run.const E 2).mul h
  have d := x.add (Run.const E (if b then 2 else 0))
  have e := y.add (Run.const E (if c then 2 else 0))
  have z := x.add (Run.one E)
  have r := y.add (Run.one E)
  cases b
  · exact (((d.eq f).conj (e.eq g)).conj ((z.eq s).conj (r.eq t))).iff fun i ↦ by
      simp [entry,exit,Diamond.corner,middle,edgeCoord,midCoord,Prod.ext_iff,Fin.ext_iff]
  exact (((z.eq f).conj (r.eq g)).conj ((d.eq s).conj (e.eq t))).iff fun i ↦ by
    simp [entry,exit,Diamond.corner,middle,edgeCoord,midCoord,Prod.ext_iff,Fin.ext_iff]

theorem testCode (b c : Bool) (wdata : SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i))
    (f : SP E fun i ↦ .idx (p i).1.val) (g : SP E fun i ↦ .idx (p i).2.val)
    (s : SP E fun i ↦ .idx (q i).1.val) (t : SP E fun i ↦ .idx (q i).2.val) :
    SP E fun i ↦ .bit (decide (∃ j k, test (w i) (u i) (p i) (q i) ((j,b),(k,c)))) := by
  have bit := addBit (atPoint (p := p) a f g) (atPoint (p := q) a s t)
  refine wdata.len.any (R := fun i j ↦ ∃ k, test (w i) (u i) (p i) (q i) ((j,b),(k,c))) ?_
  intro _ l j
  refine (wdata.len.pull l).any (R := fun i k ↦
    test (w i.1) (u i.1) (p i.1) (q i.1) ((i.2,b),(k,c))) ?_
  intro D h k
  have z := (((wdata.pull l).get (i := fun i ↦ i.2) j).pull h).get (i := fun i ↦ i.2) k
  have ends := endCode (j := fun i : Steps (fun j : Steps n ↦ n j.1) ↦ i.1.2)
    (k := fun i ↦ i.2) (p := fun i ↦ p i.1.1) (q := fun i ↦ q i.1.1) b c (j.pull h) k
    (f.pull (h.trans l)) (g.pull (h.trans l)) (s.pull (h.trans l)) (t.pull (h.trans l))
  exact ((equalBit (bit.pull (h.trans l)) z).conj ends).iff fun _ ↦ Iff.rfl

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
