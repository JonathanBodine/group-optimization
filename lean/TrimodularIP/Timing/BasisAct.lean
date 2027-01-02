import TrimodularIP.Timing.Normalized
import TrimodularIP.Timing.CostCode
import TrimodularIP.Reduction.OneCall

/-!
Program composition up to the proximity subroutine of Paper II.
-/

noncomputable section

namespace GroupOptimization.TrimodularIP.Short.Basis

open Matrix Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open scoped Classical

open Program Circuits

variable {Ω : Type*} {E : Env Ω} {m n : Ω → ℕ}
  {A : ∀ u, Mat ℤ (m u) (n u)} {U : ∀ u, Mat ℤ (n u) (n u)}
  {c : ∀ u, Fractions (n u)} {b : ∀ u, Vec ℤ (m u)}
  {w : ∀ u, Vec ℤ (n u)}

theorem normalizeAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i)))
    (hr : ∀ i, (overQ (A i)).rank = n i) (h : ∀ i, RankMinors (A i) 3) :
    ∃ V : ∀ i, Mat ℤ (n i) (n i), Act E (fun i ↦ .integerMatrix (V i)) ∧
      (∀ i, Normalizes (A i) (V i)) := by
  refine ⟨fun i ↦ transformation (A i) (hr i) (h i),?_,fun i ↦ transformation_spec (hr i) (h i)⟩
  exact computeAct u ha fun _ hs a ↦ transformationCode hs a hr h

theorem productAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i)))
    (hU : Act E (fun i ↦ .integerMatrix (U i))) :
    Act E (fun i ↦ .integerMatrix (A i * U i)) := by
  refine mapAct u (ha.pair hU) fun D p ↦ ?_
  -- Specialize Paper II's MinorExchange.product to a square right factor.
  have a : SP D (fun i ↦ .mat (overQ (A i))) := p.fst
  have b : SP D (fun i ↦ .mat (overQ (U i))) := p.snd
  have prod : SP D (fun i ↦ .mat (overQ (A i) * overQ (U i))) :=
    a.len.vec fun _ l hi ↦ (b.len.pull l).vector fun _ t hj ↦
      (((a.pull l).line hi).pull t).dot ((b.pull (t.trans l)).matrixColumn hj)
  exact prod.congr fun _ ↦ congrArg Value.mat (castMM _ _).symm

theorem costAct (u : Act E (fun _ ↦ Seed.seed true))
    (hU : Act E (fun i ↦ .integerMatrix (U i)))
    (hc : Act E (fun i ↦ .fractions (c i))) :
    Act E (fun i ↦ .integerVector (transformed (U i) (c i))) := by
  refine mapAct u (hc.pair hU) fun _ p ↦ ?_
  exact negProgram (Label.vecMulCode (clearProgram p.fst) p.snd p.snd.len)

theorem requestAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i)))
    (hb : Act E (fun i ↦ .integerVector (b i)))
    (hw : Act E (fun i ↦ .integerVector (w i))) :
    Act E (fun i ↦ (request (A i) (b i) (w i)).input) := by
  have hl := Lineality.labels u hw.len
  refine hl.pair (ha.pair (hb.pair ?_))
  refine mapAct u hw fun D h ↦ ?_
  have ones : SP D (fun i ↦ .rats (fun _ : Fin (n i) ↦ (↑(1 : ℕ) : ℚ))) :=
    h.len.vector fun F _ _ ↦ (Run.oneQ F).congr fun _ ↦ by simp
  exact (negProgram h).both ones

theorem prepareAct (u : Act E (fun _ ↦ Seed.seed true))
    (ha : Act E (fun i ↦ .integerMatrix (A i)))
    (hb : Act E (fun i ↦ .integerVector (b i)))
    (hw : Act E (fun i ↦ .integerVector (w i)))
    (hf : ∀ i, Full (A i)) (hm : ∀ i f, |orderedDet (A i) f| ≤ 3) :
    Computes E (fun i ↦ Prepared (A i) (b i) (w i)) := by
  have req := requestAct u ha hb hw
  have sz := ((indexBound ha.len).add (indexBound hw.len)).add (.const 1)
  obtain ⟨q,d,e,r⟩ := preprocess
  exact subroutine req sz fun i ↦ r (A i) (b i) (w i) (hf i) (hm i)

end GroupOptimization.TrimodularIP.Short.Basis
