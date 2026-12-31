import GeneralDeltaIP.FarmLP.Matrix
import GeneralDeltaIP.Complement.Results

/-! # Compiling the trial box to an optional bounded-entry LP -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm

open Matrix GroupSFM GroupSFM.Machine IP GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin

variable {Ω : Type} {src : Ω → Value} {s n : Ω → ℕ} {F : ∀ i, Farm (n i) (s i)}
  {lo hi w : ∀ i, Fin (n i) → ℤ} {m : Ω → ℤ}

private theorem build {E : Env Ω} {r : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ} {l h c : ∀ i, Fin (r i) → ℤ}
    (size : SP E (fun i ↦ .idx (n i))) (a : SP E (fun i ↦ .integerMatrix (A i)))
    (low : SP E (fun i ↦ .integerVector (l i))) (high : SP E (fun i ↦ .integerVector (h i)))
    (cost : SP E (fun i ↦ .integerVector (c i))) :
    SP E (fun i ↦ .pair (.integerMatrix (Gain.stack (A i) (-A i)))
      (.pair (.integerVector (Fin.append (h i) (-l i))) (.integerVector ((A i)ᵀ *ᵥ c i)))) := by
  have mat : SP E (fun i ↦ .mat (overQ (A i))) := a
  have tr : SP E (fun i ↦ .integerMatrix (A i)ᵀ) := mat.transposed size
  have b : SP E (fun i ↦ .integerVector (Fin.append (h i) (-l i))) :=
    Run.concat (U := fun _ ↦ ℤ) (encode := fun _ x ↦ Value.rat x)
      (x := h) (y := fun i ↦ -l i) high (negProgram low)
  exact (Gain.Complement.concat a (minus a)).both (b.both (tr.matrixVecZ cost))

abbrev trial {n s : ℕ} (F : Farm n s) (lo hi w : Fin n → ℤ) (m : ℤ) :=
  (F.band lo hi w m).model F.rows F.cols

theorem encodeLP (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (b : Binary src (fun i ↦ .integerVector (lo i)))
    (c : Binary src (fun i ↦ .integerVector (hi i)))
    (d : Binary src (fun i ↦ .integerVector (w i)))
    (e : Binary src (fun i ↦ .rat (m i))) :
    Binary src (fun i ↦ ((F i).trial (lo i) (hi i) (w i) (m i)).input) := by
  refine seed.pair (Binary.map seed (a.pair (b.pair (c.pair (d.pair e)))) fun _ h ↦ ?_)
  have size := h.fst.fst.add (totalCode (colWidths (F := F) h.fst))
  have low := lowCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m) h.fst h.snd.fst
  have high := highCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m) h.fst h.snd.snd.fst
  have cost := weightCode (F := F) (lo := lo) (hi := hi) (w := w) (m := m)
    h.fst h.snd.snd.snd.fst h.snd.snd.snd.snd
  exact build size (matrixCode (F := F) h.fst) low high cost

theorem takeHeight {z : ∀ i, Fin (F i).cols.n → ℤ}
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (a : Binary src (fun i ↦ (F i).input))
    (v : Binary src (fun i ↦ .integerVector (z i))) :
    Binary src (fun i ↦ .integerVector fun j : Fin (n i) ↦ z i ((F i).cols.e.symm (.inl j))) := by
  refine Binary.map seed (a.pair v) fun _ h ↦ ?_
  exact h.fst.fst.vector fun _ l j ↦
    (h.snd.pull l).entry (j := fun u ↦ u.2.castAdd (blocks (F u.1).K).n) j

end GroupOptimization.GeneralDeltaIP.Terrain.Sorted.Farm
