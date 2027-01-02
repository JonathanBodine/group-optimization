import TrimodularIP.Program
import OAI.Optimization.LinearProgramming.OracleSpec.Machine

/-!
# Binary words in the arithmetic machine
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {x y : Ω → Word} {b : Ω → Bool}

abbrev bits (w : Word) : Value := .list .bit w

theorem bitCode (E : Env Ω) (b : Bool) : SP E (fun _ ↦ .bit b) := by
  cases b
  · exact Run.no E
  exact Run.yes E

theorem emptyCode (E : Env Ω) : SP E (fun _ ↦ bits []) :=
  Run.nil E (fun _ ↦ Value.bit)

theorem consCode (hx : SP E (fun i ↦ bits (x i))) (hb : SP E (fun i ↦ .bit (b i))) :
    SP E (fun i ↦ bits (b i :: x i)) := by
  have h := hb.singleton (e := fun _ ↦ Value.bit) (a := b)
  exact h.append hx

theorem constantCode (E : Env Ω) (w : Word) : SP E (fun _ ↦ bits w) := by
  induction w with
  | nil => exact emptyCode E
  | cons b x ih => exact consCode ih (bitCode E b)

theorem tailCode (hx : SP E (fun i ↦ bits (x i))) :
    SP E (fun i ↦ bits ((x i).tail)) := by
  have hn : SP E (fun i ↦ .idx (x i).tail.length) :=
    (hx.len.sub (Run.one E)).congr fun i ↦ by simp
  refine hn.vec fun D l hi ↦ ?_
  let j := fun i : Steps (fun i ↦ (x i).tail.length) ↦
    (⟨i.2.val+1,by have hh : i.2.val < (x i.1).tail.length := i.2.isLt; rw [List.length_tail] at hh; omega⟩ :
      Fin (x i.1).length)
  exact ((hx.pull l).listGet (i := j) (hi.add (Run.one D))).congr fun i ↦ by
    simp [j,List.getElem_tail]

theorem reverseCode (hx : SP E (fun i ↦ bits (x i))) :
    SP E (fun i ↦ bits ((x i).reverse)) := by
  have hn : SP E (fun i ↦ .idx (x i).reverse.length) :=
    hx.len.congr fun i ↦ by simp
  refine hn.vec fun D l hi ↦ ?_
  let j := fun i : Steps (fun i ↦ (x i).reverse.length) ↦
    (⟨(x i.1).length - 1 - i.2.val,by
      have hh : i.2.val < (x i.1).reverse.length := i.2.isLt; rw [List.length_reverse] at hh; omega⟩ :
      Fin (x i.1).length)
  have hj := ((hx.pull l).len.sub (Run.one D)).sub hi
  exact ((hx.pull l).listGet (i := j) hj).congr fun i ↦ by
    simp [j,List.getElem_reverse,Nat.sub_sub]

def mark : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

theorem mark_inj : Function.Injective mark := by
  rintro (_|(_|_)) (_|(_|_)) <;> simp [mark]

theorem headCode (hx : SP E (fun i ↦ bits (x i))) :
    SP E (fun i ↦ .idx (mark (x i).head?)) := by
  let j (i : Ω) : Fin (x i ++ [false]).length := ⟨0,by simp⟩
  have h := (hx.append (constantCode E [false])).listGet (i := j) (Run.zero E)
  refine ((hx.len.eq (Run.zero E)).ite (Run.zero E)
    (h.holds.ite (Run.const E 2) (Run.one E))).congr fun i ↦ ?_
  suffices ∀ (z : Word) (u : Fin (z ++ [false]).length), u.val = 0 →
      (if z.length = 0 then Value.idx 0
       else if (z ++ [false]).get u = true then .idx 2 else .idx 1) =
       .idx (mark z.head?) from this _ _ rfl
  rintro (_|⟨a,l⟩) ⟨i,hi⟩ rfl
  · rfl
  cases a <;> rfl

end GroupOptimization.TrimodularIP.PriceReduction
