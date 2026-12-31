import GeneralDeltaIP.BoxBranch.Shift
import GeneralDeltaIP.BoxBranch.Finalize
import GeneralDeltaIP.BoxLP.Results

/-! # One choice of outward bounds -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.Box

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin
open Clause (Literal)

variable {Ω : Type} {src : Ω → Value} {n m : Ω → ℕ} {C : ∀ i, System (Fin (n i))}
    {t w : ∀ i, Fin (n i) → ℤ} {L : ∀ i, Labelling.{0} (n i)} {g r : ℕ}

theorem readGrid (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (gridData : Binary src (fun i ↦ .integerVector (t i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ a : ∀ i, Result (n i), (∀ i, localBest (C i) (w i) (L i) (t i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have floors := floorCode arg.fst gridData
  have graph := roundingCode arg.fst arg.snd.fst gridData
  have lab := shiftCode (t := t) (L := L) arg.fst arg.snd.snd.snd floors
  obtain ⟨b,h,out⟩ := Clause.optimize (C := fun i ↦ rounding (C i) (t i)) (w := w)
    (L := fun i ↦ shift (L i) (t i)) (arg.fst.pair (graph.pair (arg.snd.snd.fst.pair lab)))
    size (fun i ↦ retainPacking _ _ r (pack i))
  exact ⟨fun i ↦ recover (t i) (b i),fun i ↦ fromBits _ _ _ _ _ (h i),
    recoverCode (a := b) (t := t) arg.fst floors out⟩

theorem one {d : ∀ i, Literal (Fin (n i)) → ℤ}
    (arg : Binary src (fun i ↦ input (C i) (w i) (L i)))
    (lim : Binary src (fun i ↦ (Numbering.fin (n i)).node.weights (d i)))
    (size : ∀ i, (L i).m ≤ g) (pack : ∀ i, Clause.Packing (signs (C i)) r) :
    ∃ (t : ∀ i, Fin (n i) → ℤ) (a : ∀ i, Result (n i)),
      (∀ i, (∃ x, region (C i) (d i) x) → best (C i) (d i) (tilt (C i).k (w i)) (grid (t i))) ∧
      (∀ i, localBest (C i) (w i) (L i) (t i) (a i)) ∧
      Binary src (fun i ↦ (a i).encode) := by
  have prices := Binary.map arg.fst arg fun _ h ↦
    tiltCode (k := fun i ↦ (C i).k) (w := w) h.snd.fst.fst h.snd.snd.fst
  obtain ⟨t,opt,data⟩ := gridCode (C := C) (d := d) arg.fst arg.snd.fst lim prices
    (fun i ↦ (gridDigits _ _).1)
  obtain ⟨a,ok,out⟩ := readGrid arg data size pack
  exact ⟨t,a,opt,ok,out⟩

end GroupOptimization.GeneralDeltaIP.Stable.Box
