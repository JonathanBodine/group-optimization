import TrimodularIP.Timing.Decode

/-!
Construction and recovery for the single short call of Proposition 2.3.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Translation

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine Circuits
open scoped Classical

open Program
variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
    {M : ∀ u, Mat ℤ (m u) (n u)} {b : ∀ u, Vec ℤ (m u)} {v : ∀ u, Fractions (n u)}
    {w c : ∀ u, Vec ℤ (n u)} {t : Ω → ℕ}

/-- Execute the query and undo the translation. Only the bound on the
compressed cost appears in the subroutine's dimension estimate. -/
theorem solveWindow (solve : UnitBox.BinarySolver)
    (u : Act E (fun _ ↦ Seed.seed true))
    (hm : Act E (fun i ↦ .integerMatrix (M i))) (hb : Act E (fun i ↦ .integerVector (b i)))
    (hv : Act E (fun i ↦ .fractions (v i))) (hc : Act E (fun i ↦ .integerVector (c i)))
    (hn : ∀ i, 1 ≤ n i) (hf : ∀ i, Full (M i))
    (hd : ∀ i f, |orderedDet (M i) f| ≤ 3) (ha : ∀ i j k, |M i j k| ≤ 3)
    (hq : ∀ i, HasBlock (M i)) (h : ∀ i, Proximity (M i) (b i) (w i) (v i).val)
    (ht : Time E.N t) (hw : ∀ i j, (c i j).natAbs ≤ 2 ^ t i)
    (hp : ∀ i, Preserves (w i) (c i) (cutoff (n i))) :
    ∃ x : ∀ i, Option (Vec ℤ (n i)), Act E (fun i ↦ vectorReply (x i)) ∧
      ∀ i, Best (M i) (b i) (w i) (x i) := by
  let S := fun i ↦ window (M i) (b i) (v i).val
  let s := fun i ↦ 6 * n i
  let k := fun i ↦ (S i).k
  let p := fun i ↦ parent (k i) (s i)
  let r := fun i ↦ (slots (k i) (s i)).card
  have bounds := fun i j ↦ window_bounds (hn i) (h i).feasible (ha i) j
  have hk : ∀ i j, k i j ≤ s i := fun i j ↦ (bounds i j).2
  obtain ⟨hs,hl,hk'⟩ := windowAct u hm hb hv hk
  have hp' : Act E (fun i ↦ .indices fun j ↦ (p i j).val) := by
    refine mapAct u (hk'.pair hc.len) fun D x ↦ ?_
    exact parentCode x.fst ((Run.const D 6).mul x.snd)
  have hx := encodeAct (S := S) (p := p) u hm hl hk' hp' hc
  have hr : Time E.N r := indexBound hp'.len
  obtain ⟨o,ho,ok⟩ := invoke (S := S) (p := p) solve hx (indexBound hm.len)
    (indexBound hc.len) hr ht
    (fun i ↦ (S i).admissible (p i) (hf i) (hd i)) ha
    (fun i j ↦ (bounds i j).1) hw
  refine ⟨fun i ↦ (o i).map (fun z ↦ shift (v i).val + Strip.restrict z),?_,fun i ↦ ?_⟩
  · exact mapAct u ((hs.pair hp'.len).pair ho) fun _ x ↦
      translateCode (x := o) x.fst.snd x.fst.fst x.snd
  exact (h i).box_answer (hn i) (ha i) (hq i) (column_count (k i) (s i) (hk i))
    (hp i) (ok i)

end GroupOptimization.TrimodularIP.Short.Translation
