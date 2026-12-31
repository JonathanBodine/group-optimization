import GeneralDeltaIP.FarmExceptions.Choices
import GeneralDeltaIP.SiteOracle.Marked
import GroupOptimization.GroupConstrainedIP.Lemmas.Columns.Expanding
import GroupOptimization.Tape.Tables

/-! # Computing the individual instructions of a branch -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted

open Gain GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical


namespace Exc

open Graphic.Grid Finset
variable {Ω : Type} {E : Env Ω} {s p B m : Ω → ℕ} {g : ℕ}
  {L : ∀ i, Labelling.{0} (p i)} {j : ∀ i, Fin (s i)}

theorem orderCode (lab : SP E (fun i ↦ (L i).input)) :
    SP E (fun i ↦ .idx (L i).m) := lab.labellingGroup.snd.len

theorem radius (R : SP E (fun i ↦ .idx (B i))) :
    SP E (fun i ↦ .idx (side (B i))) := (R.add R).add (Run.one E)

theorem widthCode (R : SP E (fun i ↦ .idx (B i))) (M : SP E (fun i ↦ .idx (m i))) :
    SP E (fun i ↦ .idx (width (B i) (m i))) := by
  have r := radius R
  exact ((r.mul r).mul r).mul M

theorem heightCode {v : ∀ i, Fin (width (B i) (m i))}
    (R : SP E (fun i ↦ .idx (B i))) (M : SP E (fun i ↦ .idx (m i)))
    (key : SP E (fun i ↦ .idx (v i).val)) :
    SP E (fun i ↦ .integerVector (heights (B i) (m i) (v i))) := by
  have r := radius R
  have rr := r.mul r
  have all := (rr.mul r).gridRow M key
  have both := rr.gridRow r all
  have x := (r.gridRow r both).castQ.subQ R.castQ
  have y := (r.unpackVertex r both).castQ.subQ R.castQ
  have z := (r.unpackVertex rr all).castQ.subQ R.castQ
  refine (Run.const E 3).vector fun D l t ↦ ?_
  refine ((t.eq (Run.zero D)).ite (x.pull l)
    ((t.eq (Run.one D)).ite (y.pull l) (z.pull l))).congr ?_
  rintro ⟨i,j⟩
  fin_cases j <;> simp [heights,coord] <;> rfl

def command {s p : ℕ} (L : Labelling.{0} p) (G : Guess s L.G) (j : Fin s) : Value :=
  .pair (.bit (decide (j ∈ G.sites))) (.pair (.integerVector (G.h j)) (.groupIndex L.e (G.a j)))

theorem commandCode {u : ∀ i, Fin (count (s i) (B i) (L i).m g)}
    (size : SP E (fun i ↦ .idx (s i))) (R : SP E (fun i ↦ .idx (B i)))
    (lab : SP E (fun i ↦ (L i).input))
    (branch : SP E (fun i ↦ .idx (u i).val))
    (site : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ command (L i) (list (s i) (B i) g (L i) (u i)) (j i)) := by
  let w := fun i ↦ width (B i) (L i).m
  let T := fun i ↦ Stable.smallSet (Stable.Numbering.fin (s i * w i)) (g-1) (u i)
  let v := fun i ↦ selected (B i) (L i) (T i) (j i)
  have M := orderCode (L := L) lab
  have W := widthCode R M
  have bits : SP E (fun i ↦ .mask (T i)) := by
    have code := Stable.smallCode (g-1) (L := fun i ↦ Stable.Numbering.fin (s i * w i))
      (a := u) (size.mul W) branch
    refine code.congr fun i ↦ ?_
    apply congrArg (Value.vec (s i * w i))
    funext y
    exact congrArg Value.bit (decide_eq_decide.mpr Iff.rfl)
  have mask : SP E (fun i ↦ .mask (options (T i) (j i))) := by
    refine W.mask fun _ l k ↦ ?_
    have test := (bits.pull l).mem (i := fun i : Steps w ↦ pack (j i.1) i.2) ((W.pull l).packIndex
      (i := fun i : Steps w ↦ j i.1) (v := fun i : Steps w ↦ i.2) (site.pull l) k)
    exact test.iff fun _ ↦ by simp [options]
  have live := W.any (R := fun i x ↦ x ∈ options (T i) (j i)) fun _ l t ↦ (mask.pull l).mem t
  have key : SP E (fun i ↦ .idx (v i).val) :=
    ForestCode.preferCode (x := fun i ↦ ⟨0,by
      have pos : 0 < (L i).m := Nat.zero_le _ |>.trans_lt ((L i).e.symm 0).isLt
      unfold width side
      positivity⟩) (Run.zero E) mask
  refine (live.iff ?_).both ((heightCode (v := v) R M key).both (Q := fun _ _ ↦ True) ?_)
  · intro i
    exact ⟨fun h ↦ mem_filter.mpr ⟨mem_univ _,h⟩,fun h ↦ (mem_filter.mp h).2⟩
  · have r := radius R
    refine (M.unpackVertex ((r.mul r).mul r) key).congr fun i ↦ ?_
    change Value.idx (col (v i)).val = Value.idx ((L i).e.symm (target (B i) (L i) (v i))).val
    rw [target,Equiv.symm_apply_apply]

end Exc
end GroupOptimization.GeneralDeltaIP.Terrain.Sorted
