import GroupOptimization.Verifier.SparseRows
import GroupOptimization.Verifier.Lists
import GroupOptimization.RAM.LinearSolve

/-!
# Cost of checking a sparse system with a positive common scale

Every term of every equation supplies one column in the dense
matrix. The induced sums over repeated variables are explicit. Only
the consistency bit of the rectangular solve is retained.
-/

namespace GroupOptimization.GroupSFM.Machine

open Verifier Polyhedra
open scoped Classical

namespace Value

def symbol (s : Symbol) := pair (.idx s.1.toNat) (.pair (.rat s.2.1) (.rat s.2.2))

def term (t : Symbol × ℤ) := pair (.symbol t.1) (.rat t.2)

abbrev form := list term

def sparseRow (r : Row) := pair (.form r.1) (.rat r.2)

abbrev rows := list sparseRow

end Value

namespace Run

variable {Ω : Type*} {E : Env Ω} {a b : Ω → Symbol} {r : Ω → Form} {R : Ω → Rows}

theorem symbolEq (ha : SP E (fun u ↦ .symbol (a u)))
    (hb : SP E (fun u ↦ .symbol (b u))) :
    SP E (fun u ↦ .bit (decide (a u = b u))) := by
  have h := ha.fst.eq hb.fst
  have h₁ := ha.snd.fst.eqQ hb.snd.fst
  have h₂ := ha.snd.snd.eqQ hb.snd.snd
  exact (h.conj (h₁.conj h₂)).iff fun u ↦ by
    rcases a u with ⟨_ | _,_,_⟩ <;> rcases b u with ⟨_ | _,_,_⟩ <;> simp

theorem allSymbols (h : SP E (fun u ↦ .rows (R u))) :
    SP E (fun u ↦ .list .symbol (symbols (R u))) := by
  refine h.flatList (α := fun _ ↦ Symbol) (enc := fun _ ↦ Value.symbol)
    (f := fun _ r ↦ r.1.map Prod.fst) fun _ _ hr ↦ ?_
  exact hr.fst.listMap (B := fun _ ↦ Symbol) (f := fun _ ↦ Prod.fst)
    (d := fun _ ↦ Value.symbol) fun _ _ ht ↦ ht.fst

theorem sumInts {xs : Ω → List ℤ} (h : SP E (fun u ↦ .list (fun z : ℤ ↦ .rat z) (xs u))) :
    SP E (fun u ↦ .rat (xs u).sum) := by
  refine (h.sumQArray (x := fun u i ↦ ↑((xs u).get i))).congr fun u ↦ ?_
  rw [← List.sum_ofFn, show (fun i ↦ (↑((xs u).get i) : ℚ)) = (Int.cast ∘ (xs u).get)
    from rfl, ← List.map_ofFn, List.ofFn_get]
  simp

theorem coefficient (h : SP E (fun u ↦ .form (r u)))
    (ha : SP E (fun u ↦ .symbol (a u))) :
    SP E (fun u ↦ .rat (coeff (r u) (a u))) := by
  refine sumInts (h.listMap (B := fun _ ↦ ℤ) (d := fun _ z ↦ .rat z)
    (f := fun u t ↦ if a u = t.1 then t.2 else 0) fun D l ht ↦ ?_)
  exact (((ha.pull l).symbolEq ht.fst).iteQ ht.snd (zeroQ D)).congr fun _ ↦ by simp

theorem consistent (h : SP E (fun u ↦ .rows (R u))) :
    SP E (fun u ↦ .bit (decide (Consistent (R u)))) := by
  have hn := h.allSymbols
  have ha : SP E (fun u ↦ .mat ((matrix (R u)).map (Int.castRingHom ℚ))) := by
    refine h.len.vec fun D l hi ↦ ?_
    have hr := (h.pull l).listGet (i := fun i ↦ i.2) hi
    refine (hn.len.pull l).vector fun F k hj ↦ ?_
    exact (hr.fst.pull k).coefficient
      ((hn.pull (k.trans l)).listGet (i := fun j ↦ j.2) hj)
  have hb : SP E (fun u ↦ .rats (intVec ℚ (rhs (R u)))) := by
    exact h.len.vector fun _ l hi ↦ ((h.pull l).listGet (i := fun i ↦ i.2) hi).snd
  exact (ha.linearSolve hn.len hb).fst.iff fun u ↦
    (Elimination.solve_iff _ _).trans (consistent_iff _).symm

end Run
end GroupOptimization.GroupSFM.Machine
