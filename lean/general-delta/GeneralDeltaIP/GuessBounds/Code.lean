import GeneralDeltaIP.GuessBounds.Basic
import GroupOptimization.Tape.Tables
import TrimodularIP.SearchCode.Compose

/-! # Computing the correction table from a set of digit slots -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Box.Guess

open GroupSFM GroupSFM.Machine
open Clause (Literal)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n k : Ω → ℕ}
    {S : ∀ i, Finset (Literal (Fin (n i)) × Fin (width (k i)))}

private theorem atSlot {n k : ℕ} (u : Fin (Numbering.fin n).node.n) (j : Fin (width k)) :
    (slots n k).e (Graphic.Grid.pack u j) = ((Numbering.fin n).node.e u, j) :=
  congrArg (Equiv.prodCongr (Numbering.fin n).node.e (Numbering.fin (width k)).e)
    (finProdFinEquiv.symm_apply_apply (u,j))

private theorem corrections (radius : SP E (fun i ↦ .idx (k i)))
    (bits : SP E (fun i ↦ (slots (n i) (k i)).bits (S i)))
    {u : ∀ i, Fin (Numbering.fin (n i)).node.n}
    (key : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ Value.integerVector (fun j : Fin (width (k i)) ↦
      if ((Numbering.fin (n i)).node.e (u i),j) ∈ S i then
        2 * ((j.val : ℤ) - k i - k i) + 1 else 0)) := by
  have side : SP E (fun i ↦ .idx (width (k i))) := (radius.add radius).add (Run.one E)
  unfold Numbering.bits Numbering.table at bits
  refine side.vector fun D l j ↦ ?_
  have index := (side.pull l).packIndex (key.pull l) j
  have test := (bits.pull l).get (i := fun i ↦ Graphic.Grid.pack (u i.1) i.2) index
  have r := (radius.pull l).castQ
  have v := (j.castQ.subQ r).subQ r
  refine (test.holds.ite ((v.addQ v).addQ (Run.oneQ D)) (Run.zeroQ D)).congr fun i ↦ ?_
  by_cases h : ((Numbering.fin (n i.1)).node.e (u i.1),i.2) ∈ S i.1 <;>
    simp [atSlot, h, two_mul]

theorem decodeCode (size : SP E (fun i ↦ .idx (n i))) (radius : SP E (fun i ↦ .idx (k i)))
    (bits : SP E (fun i ↦ (slots (n i) (k i)).bits (S i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).node.weights (decode (k := k i) (S i))) := by
  have count : SP E (fun i ↦ .idx (Numbering.fin (n i)).node.n) := size.mul (Run.const E 2)
  refine count.vector fun D l u ↦ ?_
  have row := corrections (n := fun i ↦ n i.1) (S := fun i ↦ S i.1)
    (u := fun i ↦ i.2) (radius.pull l) (bits.pull l) u
  unfold Value.integerVector Value.rats at row
  have r := (radius.pull l).castQ
  exact ((r.addQ r).addQ row.sumQArray).congr fun _ ↦ by simp [decode, two_mul]

end GroupOptimization.GeneralDeltaIP.Stable.Box.Guess
