import GeneralDeltaIP.StableRecover.Call
import GeneralDeltaIP.StableRecover.Selection
import GeneralDeltaIP.StableBranch.Results
import GeneralDeltaIP.WeightedGap.Basic

/-! # Sweeping a membership mask on the integer machine

Compute the target once. The immutable graph, weights and target
are available at every step, so only a mask needs to be stored.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Recovery

open Finset GroupSFM GroupSFM.Machine TrimodularIP.Margin GroupConstrainedIP.Certificates

variable {r : ℕ} {Ω : Type} {src : Ω → Value} {n : Ω → ℕ}
  {G : ∀ i, Graph (Fin (n i))} {A B : ∀ i, Finset (Fin (n i))}
  {w : ∀ i, Fin (n i) → ℤ} {j : ∀ i, Fin (n i)}

theorem testCode (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (value : Binary src (fun i ↦ .rat (alpha (G i) (A i) (w i))))
    (current : Binary src (fun i ↦ (Numbering.fin (n i)).bits (B i)))
    (idx : Binary src (fun i ↦ .idx (j i).val))
    (pack : ∀ i, Pack (G i) (B i) r) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (test (G i) (A i) (w i) (B i) (j i))) := by
  have seed : Binary src (fun _ ↦ Seed.seed true) := arg.fst
  have erased : Binary src (fun i ↦ (Numbering.fin (n i)).bits ((B i).erase (j i))) := by
    simp_rw [bits_mask] at current ⊢
    exact Binary.map seed (current.pair idx) fun _ h ↦ h.fst.erase h.snd
  have request : Binary src (fun i ↦ input (G i) ((B i).erase (j i)) (w i)) :=
    seed.pair (arg.snd.fst.pair (erased.pair arg.snd.snd.snd))
  have read := callValue code request (fun i ↦ Pack.mono (pack i) (erase_subset _ _))
  refine Binary.map seed ((read.pair value).pair (erased.pair current)) fun _ h ↦ ?_
  refine ((h.fst.fst.eqQ h.fst.snd).ite h.snd.fst h.snd.snd).congr fun i ↦ ?_
  by_cases eq : alpha (G i) ((B i).erase (j i)) (w i) = alpha (G i) (A i) (w i) <;>
    simp [test,eq]

theorem sweep (code : ValueAt r)
    (arg : Binary src (fun i ↦ input (G i) (A i) (w i)))
    (pack : ∀ i, Pack (G i) (A i) r) :
    Binary src (fun i ↦ (Numbering.fin (n i)).bits (selection (G i) (A i) (w i) (n i))) := by
  let B := fun i ↦ selection (G i) (A i) (w i)
  let data := fun i ↦ input (G i) (A i) (w i)
  let target := fun i ↦ Value.rat (alpha (G i) (A i) (w i))
  let tape := fun i ↦ Value.pair (data i) (target i)
  let state := fun i k ↦ (Numbering.fin (n i)).bits (B i k)
  refine (arg.pair (callValue code arg pack)).seq ?_
  have fixed := Binary.arg data target
  have init : Binary tape (fun i ↦ (Numbering.fin (n i)).bits (A i)) :=
    fixed.fst.snd.snd.fst
  have count : Binary tape (fun i ↦ .idx (n i)) := Act.len init
  refine Binary.loop (v := state) count init ?_ ?_
  · refine (init.sized.pull Sigma.fst).mono fun i ↦ ?_
    simp [state,size,bits_mask]
  have d := Binary.arg (fun i : Steps n ↦ tape i.1)
    (fun i ↦ .pair (.idx i.2.val) (state i.1 i.2.val))
  have step := testCode code (G := fun i : Steps n ↦ G i.1) (A := fun i ↦ A i.1)
    (w := fun i ↦ w i.1) (B := fun i ↦ B i.1 i.2.val) (j := fun i ↦ i.2)
    d.fst.fst d.fst.snd d.snd.snd d.snd.fst
    (fun i ↦ Pack.mono (pack i.1) (invariant _ _ _ _).1)
  exact step.congr fun i ↦ congrArg (Numbering.fin (n i.1)).bits (selection_succ _ _ _ i.2).symm

end GroupOptimization.GeneralDeltaIP.Stable.Recovery
