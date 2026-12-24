import TrimodularIP.Timing.SolveWindow
import TrimodularIP.Timing.CompressionInput

/-!
Invoking the compression algorithm on the working objective.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Circuits
open scoped Classical

namespace Translation

open Program
variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {M : ∀ u, Mat ℤ (m u) (n u)} {b : ∀ u, Vec ℤ (m u)} {v : ∀ u, Fractions (n u)}
    {w : ∀ u, Vec ℤ (n u)}

theorem compressAct (compress : TimedCompression)
    (u : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ .integerVector (w i))) (hn : ∀ i, 0 < n i) :
    ∃ (c : ∀ i, Vec ℤ (n i)) (t : Ω → ℕ),
      Act E (fun i ↦ .integerVector (c i)) ∧ Time E.N t ∧
      (∀ i j, (c i j).natAbs ≤ 2 ^ t i) ∧
      ∀ i, Preserves (w i) (c i) (cutoff (n i)) := by
  have sz := indexBound hw.len
  obtain ⟨q,d,e,f,hq⟩ := compress
  obtain ⟨x,hx,ok⟩ := subroutine (u.pair hw) sz (fun i ↦ hq (w i) (hn i))
  choose c he hc hp using ok
  exact ⟨c,_,actCongr hx he,(sz.add (.const 2)).pow f,hc,hp⟩

theorem solveAtVertex (solve : UnitBox.BinarySolver) (compress : TimedCompression)
    (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (M i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hv : Act E (fun i ↦ .fractions (v i))) (hw : Act E (fun i ↦ .integerVector (w i)))
    (hn : ∀ i, 1 ≤ n i) (hf : ∀ i, Full (M i))
    (hd : ∀ i f, |orderedDet (M i) f| ≤ 3) (ha : ∀ i j k, |M i j k| ≤ 3)
    (hq : ∀ i, HasBlock (M i)) (h : ∀ i, Proximity (M i) (b i) (w i) (v i).val) :
    ∃ x : ∀ i, Option (Vec ℤ (n i)), Act E (fun i ↦ vectorReply (x i)) ∧
      ∀ i, Best (M i) (b i) (w i) (x i) := by
  obtain ⟨c,t,hc,ht,he,hp⟩ := compressAct compress u hw hn
  exact solveWindow solve u hm hb hv hc hn hf hd ha hq h ht he hp

end Translation

end GroupOptimization.TrimodularIP.Short
