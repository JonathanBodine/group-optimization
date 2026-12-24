import TrimodularIP.BitCode.Tree
import TrimodularIP.BitCode.CoeffCode

/-!
# Comparisons with one half, the initial mask and the separating cut
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Nearby.Job

open Matrix Circuits Polyhedra IP GroupConstrainedIP GroupSFM GroupSFM.Machine Finset Margin UnitBox
open scoped Classical

variable {Ω : Type} {E : Env Ω} {I : Ω → Job}

theorem smallCode {j : ∀ i, Fin (I i).m} (h : SP E (fun i ↦ (I i).src))
    (hj : SP E (fun i ↦ .idx (j i).val)) :
    SP E (fun i ↦ .bit (decide ((I i).X.slack (I i).u (j i) ≤ 1/2))) := by
  have x := h.snd.fst.snd.snd.entry (j := j) hj
  refine ((x.addQ x).leQ (Run.oneQ E)).iff fun i ↦ ?_
  have e : ((I i).s (j i) : ℝ) = (I i).X.slack (I i).u (j i) := congrFun (I i).slack _
  rw [← e]
  have he : (I i).s (j i) + (I i).s (j i) ≤ 1 ↔
      ((I i).s (j i) : ℝ) + ((I i).s (j i) : ℝ) ≤ 1 := by norm_cast
  exact he.trans (by constructor <;> intro hh <;> linarith)

theorem nearCode (h : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ .integerVector ((I i).X.nearest (I i).u)) := by
  refine h.snd.snd.fst.len.vector fun D l hj ↦ ?_
  exact ((smallCode (j := fun i ↦ i.2) (h.pull l) hj).iteQ (Run.zeroQ D)
    (Run.oneQ D)).congr fun i ↦ by simp [nearest,apply_ite Int.cast]

theorem cutCode (h : SP E (fun i ↦ (I i).src)) :
    SP E (fun i ↦ .integerVector ((I i).X.cutRow (I i).u (I i).J)) := by
  refine h.snd.snd.fst.len.vector fun D l hj ↦ ?_
  have mem := (h.snd.snd.fst.pull l).get (i := fun i ↦ i.2) hj
  have test := smallCode (j := fun i ↦ i.2) (h.pull l) hj
  exact (mem.iteQ (test.iteQ (Run.oneQ D) (Run.oneQ D).negQ)
    (Run.zeroQ D)).congr fun i ↦ by simp [cutRow,apply_ite Int.cast]

theorem flippedCode {F : ∀ i, Finset (Fin (I i).m)}
    (h : SP E (fun i ↦ (I i).src)) (hf : SP E (fun i ↦ .mask (F i))) :
    SP E (fun i ↦ .integerVector ((I i).flipped (F i))) := by
  have hn := nearCode h
  refine h.snd.snd.fst.len.vector fun D l hj ↦ ?_
  have x := (hn.pull l).entry hj
  have on := (hf.pull l).get (i := fun i ↦ i.2) hj
  exact (on.iteQ ((Run.oneQ D).subQ x) x).congr fun i ↦ by
    simp [flipped,apply_ite Int.cast]

end GroupOptimization.TrimodularIP.Nearby.Job
