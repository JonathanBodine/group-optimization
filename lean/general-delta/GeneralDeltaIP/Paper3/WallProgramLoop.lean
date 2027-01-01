import GeneralDeltaIP.Paper3.WallProgramTick

/-! # Bounded machine storage for a repeated binary potential update -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


def area (u : Bits (Place n)) :=
  Finset.univ.filter fun j ↦ u ((num n).symm j) ≠ 0

def fuel (n : ℕ) := 4*n^2+1

section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

theorem areaCode (d : SP E fun i ↦ .idx (n i)) (a : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ .mask (area (u i)) := by
  refine (size d).mask fun _ l j ↦ ?_
  obtain ⟨x,y⟩ := parts (x := fun i ↦ i.2) (d.pull l) j
  exact (atPoint (p := fun i : Steps (fun j ↦ count (n j)) ↦ (num (n i.1)).symm i.2) (a.pull l) x y).iff fun i ↦ by
    simp [area]

theorem readArea (d : SP E fun i ↦ .idx (n i)) (a : SP E fun i ↦ .mask (area (u i))) :
    SP E fun i ↦ plane (u i) := by
  refine (dim d).vec fun _ l x ↦ ((dim d).pull l).vec fun _ r y ↦ ?_
  have z := numbers (p := fun i ↦ (i.1.2,i.2)) (d.pull (r.trans l)) (x.pull r) y
  exact ((a.pull (r.trans l)).mem z).iff fun i ↦ by simp [area]

theorem loopCode (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (k : SP E fun i ↦ .idx (m i)) :
    SP E fun i ↦ plane (iterate M (w i) (m i) (fuel (n i))) := by
  let state := fun i ↦ iterate M (w i) (m i)
  have d := (W false false).len
  have steps : SP E (fun i ↦ .idx (fuel (n i))) :=
    (((Run.const E 4).mul (d.mul d)).add (Run.one E)).congr fun i ↦ by simp [fuel,pow_two]
  have mem : Storage E (fun i ↦ fuel (n i)) (fun i j ↦ .mask (area (state i j)))
      (fun _ _ _ ↦ True) := Storage.masks (size d).idx_time
  have init : SP E (fun i ↦ .mask (area (state i 0))) :=
    (size d).empty.congr fun i ↦ by simp [area,state,iterate]
  apply readArea d
  refine steps.fold init mem fun _ l _ current ↦ ?_
  have old := readArea (u := fun i : Steps (fun j ↦ fuel (n j)) ↦ state i.1 i.2.val)
    (d.pull l) current
  exact areaCode (d.pull l) (tickCode M (fun b c ↦ (W b c).pull l) old (k.pull l))

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
