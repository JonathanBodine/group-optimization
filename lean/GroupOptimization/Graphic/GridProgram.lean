import GroupOptimization.Graphic.Grid
import GroupOptimization.Minimization.AppendArrays

/-!
# Arithmetic on rectangular index sets

Invert the two-coordinate encoding by bounded search. This
implementation needs no quotient or remainder instruction.
-/

namespace GroupOptimization.GroupSFM.Machine.Run

open Graphic.Grid

variable {Ω : Type*} {E : Env Ω} {e k s : Ω → ℕ}

theorem gridRow {a : ∀ u, Fin (k u * s u)}
    (hk : SP E (fun u ↦ .idx (k u))) (hs : SP E (fun u ↦ .idx (s u)))
    (ha : SP E (fun u ↦ .idx (a u).val)) :
    SP E (fun u ↦ .idx (Graphic.Grid.row (a u)).val) := by
  let R := fun u (j : Fin (k u)) ↦ pack j (col (a u)) = a u
  have h (u) : ∃ j, R u j := ⟨_,pack_rc _⟩
  refine (hk.selectIndex (R := R) h ?_).congr fun u ↦ ?_
  · intro _ l hj
    exact ((hs.pull l).packIndex hj ((hs.unpackVertex hk ha).pull l)).eqFin (ha.pull l)
  · have he := congrArg Graphic.Grid.row (pick_spec (h u))
    rw [row_pack] at he
    rw [he]

theorem gridBlock {x : ∀ u, Fin (k u) → Fin (s u) → Value}
    (hx : SP E (fun u ↦ .vec (k u) fun j ↦ .vec (s u) (x u j)))
    (hs : SP E (fun u ↦ .idx (s u))) :
    SP E (fun u ↦ .vec (k u * s u) (flat (x u))) := by
  refine (hx.len.mul hs).vec fun _ l ha ↦ ?_
  have hk := hx.len.pull l
  have ht := hs.pull l
  exact ((hx.pull l).get (hk.gridRow ht ha)).get (ht.unpackVertex hk ha)

theorem joinGrid {A : Ω → Type*} {f : ∀ u, A u → Value}
    {x : ∀ u, Fin (e u) → A u} {q : ∀ u, Fin (k u) → Fin (s u) → A u}
    (hx : SP E (fun u ↦ .vec (e u) fun i ↦ f u (x u i)))
    (hs : SP E (fun u ↦ .idx (s u)))
    (hq : SP E (fun u ↦ .vec (k u) fun j ↦ .vec (s u) fun i ↦ f u (q u j i))) :
    SP E (fun u ↦ .vec (e u + k u * s u) fun i ↦ f u (join (x u) (q u) i)) := by
  refine (hx.appendArray (hq.gridBlock hs)).congr fun u ↦ congrArg (Value.vec _) ?_
  funext i
  induction i using Fin.addCases <;> simp [flat]

theorem joinIntegers {x : ∀ u, Fin (e u) → ℤ} {q : ∀ u, Fin (k u) → Fin (s u) → ℤ}
    (hx : SP E (fun u ↦ .heights (x u))) (hs : SP E (fun u ↦ .idx (s u)))
    (hq : SP E (fun u ↦ .vec (k u) fun j ↦ .heights (q u j))) :
    SP E (fun u ↦ .heights (join (x u) (q u))) :=
  joinGrid (f := fun _ n ↦ .rat (n : ℤ)) (x := x) (q := q) hx hs hq

theorem joinRationals {x : ∀ u, Fin (e u) → ℚ} {q : ∀ u, Fin (k u) → Fin (s u) → ℚ}
    (hx : SP E (fun u ↦ .rats (x u))) (hs : SP E (fun u ↦ .idx (s u)))
    (hq : SP E (fun u ↦ .vec (k u) fun j ↦ .rats (q u j))) :
    SP E (fun u ↦ .rats (join (x u) (q u))) :=
  joinGrid (f := fun _ ↦ .rat) (x := x) (q := q) hx hs hq

theorem frontValues {x : ∀ u, Fin (e u + k u * s u) → ℤ}
    (hx : SP E (fun u ↦ .heights (x u))) (he : SP E (fun u ↦ .idx (e u))) :
    SP E (fun u ↦ .heights (front (x u))) :=
  he.vector fun _ l hi ↦ (hx.pull l).entry
    (j := fun i : Steps e ↦ i.2.castAdd (k i.1 * s i.1)) hi

end GroupOptimization.GroupSFM.Machine.Run
