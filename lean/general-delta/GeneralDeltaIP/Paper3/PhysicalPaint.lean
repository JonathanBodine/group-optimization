import GeneralDeltaIP.Paper3.PhysicalLift

/-! # Uniform extension of the checkerboard potentials -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Paint

variable {Ω : Type} {E : Env Ω} {n m : Ω → ℕ} {z : ∀ i, Bits (Tile (n i))}
  {u : ∀ i, Bits (Place (n i))}
  {H : ∀ i, Lines (z i) (u i) (m i)}
  {V : ∀ i, Lines (rotate (z i)) (rotate (u i)) (m i)}
  {a b : ∀ i, Fin (m i+1)} {x y : ∀ i, Fin (2*n i+1)}
variable {s t : ∀ i, Fin (2*n i+1)}

theorem coordCode (d : SP E fun i ↦ .idx (2*n i+1))
    (cx : SP E fun i ↦ .idx (x i).val) (cy : SP E fun i ↦ .idx (y i).val)
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (coord (x i) (y i) (s i) (t i))) := by
  have dim : SP E fun i ↦ .idx (2*n i) :=
    (d.sub (Run.const E 1)).congr fun _ ↦ by simp
  have fst := (cx.add cy).eq (cs.add cs)
  have snd := (dim.add cx).eq ((ct.add ct).add cy)
  exact (fst.conj snd).iff fun _ ↦ Iff.rfl

theorem rowCode (cu : SP E fun i ↦ plane (u i))
    (cx : SP E fun i ↦ .idx (x i).val)
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (∃ y, coord (x i) y (s i) (t i) ∧ u i (x i,y) ≠ 0)) := by
  have r := cu.get (i := x) cx
  refine cu.len.any (R := fun i y ↦ coord (x i) y (s i) (t i) ∧ u i (x i,y) ≠ 0)
    fun D l j ↦ ?_
  have z := coordCode (n := fun i : Steps (fun i ↦ 2*n i+1) ↦ n i.1)
    (cu.len.pull l) (cx.pull l) j (cs.pull l) (ct.pull l)
  exact z.conj ((r.pull l).get (i := fun i ↦ i.2) j)

theorem entryCode (cu : SP E fun i ↦ plane (u i))
    (cs : SP E fun i ↦ .idx (s i).val) (ct : SP E fun i ↦ .idx (t i).val) :
    SP E fun i ↦ .bit (decide (lift (u i) (s i,t i) ≠ 0)) := by
  have test := cu.len.any (R := fun i x ↦ ∃ y, coord x y (s i) (t i) ∧ u i (x,y) ≠ 0)
    fun D l j ↦ rowCode (cu.pull l) j (cs.pull l) (ct.pull l)
  exact test.iff fun i ↦ by simp [lift]

theorem liftCode (cu : SP E fun i ↦ plane (u i)) :
    SP E fun i ↦ plane (lift (u i)) := by
  refine cu.len.vec fun _ l a ↦ (cu.len.pull l).vec fun _ t b ↦ ?_
  exact entryCode (cu.pull (t.trans l)) (a.pull t) b

end Paint

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
