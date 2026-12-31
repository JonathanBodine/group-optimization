import GeneralDeltaIP.SheetWord.Limit
import GeneralDeltaIP.SheetWord.Word

/-! # Packing on a single sheet

The underlying vertex determines the literal on a fixed sheet.
Consequently disjoint live sets on that sheet give disjoint site words.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

theorem Sheet.inj {V : Type} {S : Finset (State V)} (sheet : Sheet S) :
    Set.InjOn (fun x : State V ↦ x.1) S := by
  rintro ⟨u, b⟩ hx ⟨v, c⟩ hy (eq : u = v)
  subst v
  by_cases same : b = c
  · rw [same]
  have opp : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  exact (sheet _ hx hy).elim

theorem sheetLimit : SheetLimit := by
  classical
  intro V I _ _ f a lim S sheet n T live apart
  apply limit_words lim n (fun i ↦ sites (T i))
  · intro i
    exact sheetWord f _ (fun _ hx h ↦ sheet _ ((live i).1 hx) ((live i).1 h)) (live i).2
  intro i j ne
  apply disjoint_left.mpr
  intro v hi hj
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
  obtain ⟨y, hy, eq⟩ := mem_image.mp hj
  have same := sheet.inj ((live j).1 hy) ((live i).1 hx) eq
  exact disjoint_left.mp (apart ne) hx (same ▸ hy)

end GroupOptimization.GeneralDeltaIP.Flow
