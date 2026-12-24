import TrimodularIP.Compression.ReaderCode
import TrimodularIP.Compression.Parse

/-!
# Polynomial decoding of all signed coordinates
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.PriceReduction

open OAI.Optimization.LinearProgramming OracleSpec GroupSFM GroupSFM.Machine
open scoped Classical



variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {w : Ω → Word}

def stamp (n : ℕ) (w : Word) (j : ℕ) :=
  snapshot ((w.take j).foldl consume (initial n))

theorem readStorage (hn : Time E.N n) (hw : Time E.N (fun i ↦ (w i).length)) :
    Storage E (fun i ↦ (w i).length) (fun i ↦ stamp (n i) (w i)) (fun _ _ _ ↦ True) := by
  let T := Steps fun i ↦ (w i).length
  have hh (i : T) := snapshot_bounds (small_read (n i.1) ((w i.1).take i.2.val))
  constructor
  · refine (((hw.add (hn.add hn)).add (.const 9)).pull Sigma.fst).mono fun i ↦ ?_
    exact (hh i).1.trans (Nat.add_le_add (Nat.add_le_add (by rw [List.length_take]; exact min_le_right _ _)
      le_rfl) le_rfl)
  refine ((hw.add (.const 3)).pull Sigma.fst).of_time.mono fun i ↦ ?_
  exact (hh i).2.trans (Nat.add_le_add (by rw [List.length_take]; exact min_le_right _ _) le_rfl)

theorem readCode (hn : SP E (fun i ↦ .idx (n i))) (hw : SP E (fun i ↦ bits (w i))) :
    SP E (fun i ↦ .integerVector (read (n i) (w i))) := by
  have h : SP E (fun i ↦ stamp (n i) (w i) (w i).length) := by
    refine hw.len.fold (storeZero hn) (readStorage hn.idx_time hw.len.idx_time) ?_
    intro D l hi hs
    have hb := (hw.pull l).listGet (i := fun i ↦ i.2) hi
    exact (consumeCode hs hb).congr fun i ↦ by
      unfold stamp
      rw [List.take_succ_eq_append_getElem i.2.isLt,List.foldl_append]
      rfl
  unfold stamp at h
  simpa [read,snapshot] using h.snd.snd.snd

end GroupOptimization.TrimodularIP.PriceReduction
