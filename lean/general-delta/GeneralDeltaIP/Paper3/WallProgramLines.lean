import GeneralDeltaIP.Paper3.WallProgramOrder

/-! # Sorting the vertex masks to read all track heights -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

open WallGraph GeneralDeltaIP.Wall Replication Relations Function OddPivot


namespace Board
open Diamond

variable {n m : ℕ}


section
variable {Ω : Type} {E : Env Ω}
  {n m : Ω → ℕ} {w : ∀ i, Bits (Tile (n i))} {u : ∀ i, Bits (Place (n i))}
  {p q : ∀ i, Place (n i)} {x y : ∀ i, Fin (count (n i))}

variable {D : ∀ i, Fin (m i+1) → Set (Fin (count (n i)))}

theorem columns (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i))
    (b : SP E fun i ↦ .vec (m i+1) fun j ↦ .mask (D i j).toFinset)
    {x : ∀ i, Fin (2*n i+1)} (j : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .mask (column (w i) (u i) (D i) (x i)) := by
  have d := (W false false).len
  have g := arcsCode W a
  refine (dim d).mask fun _ l y ↦ ?_
  have num := numbers (p := fun i : Steps (fun j ↦ 2*n j+1) ↦ (x i.1,i.2)) (d.pull l) (j.pull l) y
  refine ((b.len.pull l).any (R := fun i k ↦ Board.num (n i.1) (x i.1,i.2) ∈
    route (w i.1) (u i.1) (D i.1 k)) ?_).iff fun i ↦ by simp [column]
  intro _ t k
  have h := thinCode M (G := fun i : Steps (fun k : Steps (fun j ↦ 2*n j+1) ↦ m k.1+1) ↦ arcs (w i.1.1) (u i.1.1))
    (g.pull (t.trans l)) ((westCode d).pull (t.trans l)) ((eastCode d).pull (t.trans l))
    ((b.pull (t.trans l)).get (i := fun i ↦ i.2) k)
  exact (h.mem (num.pull t)).iff fun i ↦ by rw [Set.mem_toFinset]; rfl

theorem readLines (M : Menger.Routine) (W : ∀ b c, SP E fun i ↦ tiles (w i) b c)
    (a : SP E fun i ↦ plane (u i)) (k : SP E fun i ↦ .idx (m i))
    (wide : ∀ i, 0 < n i) (ok : ∀ i, ready M (w i) (u i) (m i)) :
    ∃ H : ∀ i, Lines (w i) (u i) (m i), SP E fun i ↦ lines (H i) := by
  let P := fun i ↦ paths M (w i) (u i) (m i)
  have good (i) : TrackNet.pack (arcs (w i) (u i)) (west (n i)) (east (n i)) (P i) :=
    M.pack _ _ _ _ (ok i)
  choose H sorted using fun i ↦ ordered (wide i) (good i)
  choose card eq using sorted
  have b := (scanCode M W a k).2.2
  refine ⟨H,(k.add (Run.one E)).vec fun _ l j ↦ (a.len.pull l).vec fun _ t x ↦ ?_⟩
  have col := columns M (x := fun i ↦ i.2)
    (fun b c ↦ (W b c).pull (t.trans l)) (a.pull (t.trans l)) (b.pull (t.trans l)) x
  have idx := col.orderedIndices (r := fun i ↦ m i.1.1+1) (fun i ↦ card i.1.1 i.2)
  exact (idx.get (i := fun i ↦ i.1.2) (j.pull t)).congr fun i ↦
    congrArg Value.idx (eq i.1.1 i.2 i.1.2).symm

end

end Board

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
