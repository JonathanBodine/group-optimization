import GeneralDeltaIP.OddSearchCode.Results
import GeneralDeltaIP.OddReduce.Results
import GeneralDeltaIP.OddProgram.Results

/-! # Saturated binary reduction on the deterministic machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.OddPivot

open Finset Matrix Module Binary Function Cap Saturation
open GroupSFM GroupSFM.Machine GroupConstrainedIP
open scoped Classical

variable {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {I : ∀ i, Fin (r i) → Fin (n i)}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}

theorem reduceCode (D : ℕ) (data : SP E (fun i ↦ matrix (chart (H i) (I i))))
    (v : ∀ i, valid (H i) (I i)) (cap : ∀ i, rho (Cap.rowSpace (H i)) ≤ D) :
    SP E (fun i ↦ .integerMatrix (reduce (chart (H i) (I i)))) := by
  refine data.len.vec fun _ l j ↦ ?_
  have row := (data.pull l).get (i := fun i ↦ i.2) j
  refine row.len.vector fun _ k s ↦ ?_
  exact lookUp (values D) ((row.pull k).entry s)
    (fun i ↦ values_ok _ _ (v i.1.1) (cap i.1.1) i.1.2 i.2) (fun q ↦ (bit q : ℚ))

theorem compute : Compute := by
  intro D Ω E r n H data full cap
  have src : SP E (fun i ↦ .mat (overQ (H i))) := data.snd
  let J := fun i ↦ Normal.cols (full i)
  have v (i) : valid (H i) (J i) := (Normal.unit (full i)).ne_zero
  have tr := src.transposed data.fst
  have order : SP E (fun i ↦ indices (J i)) :=
    tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
  let I := fun i ↦ search (H i) (J i) (Nat.log 2 D)
  have ok (i) := search_ok _ _ (v i) (cap i)
  have pivot := searchCode D (Nat.log 2 D) order data.fst data.snd v cap
  have q := chartCode pivot data.fst data.snd (fun i ↦ (ok i).1)
  have b := reduceCode D q (fun i ↦ (ok i).1) cap
  refine ⟨I,pivot.both (q.both b),fun i ↦ ?_⟩
  obtain ⟨validI,readyI⟩ := ok i
  obtain ⟨identity,identity2,span,ind,odd⟩ := reduce_ok (H i) (I i) validI readyI
  exact ⟨validI,odd,readyI,identity,identity2,span,ind⟩

theorem program : Program := program_of compute

end GroupOptimization.GeneralDeltaIP.OddPivot
