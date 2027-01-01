import GeneralDeltaIP.Paper3.PhysicalInternal
import GeneralDeltaIP.Paper3.PhysicalResults

/-! # Computing the grid points at both ends of a diamond edge -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP
open WallGraph Grid Interior Replication Relations Function Diamond
open scoped Classical

namespace Paint
variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}

theorem pointCode {x y : ∀ i, Fin (2*n i+1)}
    (ev : ∀ i, ((x i).val+(y i).val)%2 = 0)
    (d : SP E fun i ↦ .idx (2*n i + 1))
    (X : SP E fun i ↦ .idx (x i).val) (Y : SP E fun i ↦ .idx (y i).val) :
    (SP E fun i ↦ .idx (point (x i,y i)).1.val) ∧
    (SP E fun i ↦ .idx (point (x i,y i)).2.val) := by
  have eq (i) : coord (x i) (y i) (point (x i,y i)).1 (point (x i,y i)).2 :=
    coord_iff.mpr ⟨ev i,rfl⟩
  have dim : SP E fun i ↦ .idx (2*n i) :=
    (d.sub (Run.const E 1)).congr fun _ ↦ by simp
  constructor
  · let P (i) (j : Fin (2*n i+1)) := (x i).val + (y i).val = j.val + j.val
    have hit (i) : ∃ s, P i s := ⟨_,(eq i).1⟩
    have t := d.selectIndex (R := P) hit (fun _ l j ↦ ((X.add Y).pull l).eq (j.add j))
    refine t.congr fun i ↦ congrArg Value.idx ?_
    have h := pick_spec (hit i)
    unfold P at h
    have := (eq i).1
    omega
  let Q (i) (j : Fin (2*n i+1)) := 2*n i + (x i).val = j.val + j.val + (y i).val
  have hit (i) : ∃ s, Q i s := ⟨_,(eq i).2⟩
  have t := d.selectIndex (R := Q) hit
    (fun _ l j ↦ ((dim.add X).pull l).eq ((j.add j).add (Y.pull l)))
  refine t.congr fun i ↦ congrArg Value.idx ?_
  have h := pick_spec (hit i)
  unfold Q at h
  have := (eq i).2
  omega

theorem edgeCode (b : Bool) {x : ∀ i, Fin (n i)}
    (X : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .idx (edgeCoord (x i,b)).val :=
  ((Run.const E 2).mul X).add (Run.const E (if b then 2 else 0))

theorem midCode (b : Bool) {x : ∀ i, Fin (n i)}
    (X : SP E fun i ↦ .idx (x i).val) :
    SP E fun i ↦ .idx (midCoord (x i,b)).val :=
  ((Run.const E 2).mul X).add (Run.one E)

end Paint

end GroupOptimization.GeneralDeltaIP.Paper.S3.Subwall.Program
