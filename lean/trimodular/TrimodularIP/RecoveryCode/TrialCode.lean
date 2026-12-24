import TrimodularIP.RecoveryCode.TrialMatch

/-! # A timed individual trial, including direct verification -/

noncomputable section

namespace GroupOptimization.TrimodularIP.UnitBox.Recovery

open Matrix Finset Circuits Polyhedra IP GroupConstrainedIP Certificates GroupSFM GroupSFM.Machine
open Short Program Margin
open scoped Classical

variable {Ω : Type} {E : Env Ω} {m n : Ω → ℕ} {X Y : ∀ i, UnitBox (Fin (m i)) (n i)}
  {x y w c : ∀ i, Vec ℤ (n i)} {a b t : Ω → ℤ} {k T : Ω → ℕ} {src : Ω → Value}

variable {q : Tester}

def Attempt {m n : ℕ} (q : Tester) (X : UnitBox (Fin m) n) (w : Vec ℤ n)
    (T : ℕ) (a b : ℤ) (y : Value) :=
  ∃ stop out, y = .pair (.bit stop) out ∧ Outcome X w T stop out ∧
    MatchesPlan q X w T a b stop out

theorem positiveCode (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (hT : Binary src (fun i ↦ token (m i) (T i)))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) (hk : Binary src (fun i ↦ .idx (k i)))
    (hw : ∀ i, Window (X i) (w i) (a i) (b i) (k i)) (ha : ∀ i, q (X i) (w i) (a i) (T i)) :
    Computes (binaryEnv src) (fun i ↦ Attempt q (X i) (w i) (T i) (a i) (b i)) := by
  let t := fun i ↦ threshold q (X i) (w i) (T i) (a i) (b i) (k i)
  let Y := fun i ↦ stage q (X i) (w i) (t i) (T i) (m i)
  have hf (i) : Fixing (w i) (t i) (T i) (X i) (Y i) :=
    (stage_correct test (hx i) (m i) le_rfl).1
  have hy (i) (j) : j ∈ (Y i).fixed :=
    (stage_correct test (hx i) (m i) le_rfl).2 j j.isLt
  have ht : Binary src (fun i ↦ .rat (t i)) :=
    searchCode test hx hl seed arg hT h hk (fun i ↦ (hw i).lt)
  -- Store the lower endpoint once. Every fixing iteration reads it.
  let u := fun i ↦ Value.pair (Seed.seed true) (.rat (t i))
  let v := fun i ↦ Value.pair ((X i).encoded (w i)) (token (m i) (T i))
  have d := Binary.arg u v
  have hd := stageCode (X := X) (w := w) (T := T) (t := t) test hx hl
    d.fst.fst d.snd.fst d.fst.snd d.snd.snd
  have fixed := ((seed.pair ht).pair (arg.pair hT)).seq (d.fst.pair hd)
  -- Share the fixed box and its computed candidate with the check and output.
  let z := fun i ↦ (Y i).encoded (w i)
  have f := Binary.arg u z
  have hc := candidateCode (w := w) (fun i ↦ (hf i).valid) f.fst.fst f.snd
  have ready := fixed.seq (f.pair hc)
  have g := Binary.arg (fun i ↦ Value.pair (u i) (z i))
    (fun i ↦ .integerVector (candidate (hf i).valid))
  have check := Binary.map g.fst.fst.fst g fun D r ↦
    (consistentCode (Y := Y) (w := w) (t := t) (x := fun i ↦ candidate (hf i).valid)
      r.fst.snd r.fst.fst.snd r.snd).both ((Run.yes D).both r.snd)
  refine ⟨_,ready.seq check,fun i ↦ ?_⟩
  obtain ⟨hyes,hub⟩ := after_search test (hx i) (hw i) (ha i)
  exact ⟨_,_,rfl,checked (hf i) (hy i) hyes hub,
    MatchesPlan.checked (hw i) (ha i) (z := t i) rfl (hf i) (hy i)⟩

theorem trialCode (test : Access q)
    (hx : ∀ i, (X i).Admissible) (hl : ∀ i, 2 ≤ T i)
    (seed : Binary src (fun _ ↦ Seed.seed true))
    (arg : Binary src (fun i ↦ (X i).encoded (w i)))
    (hT : Binary src (fun i ↦ token (m i) (T i)))
    (h : Binary src (fun i ↦ .integerPair (a i) (b i))) (hk : Binary src (fun i ↦ .idx (k i)))
    (hw : ∀ i, Window (X i) (w i) (a i) (b i) (k i)) :
    Computes (binaryEnv src) (fun i ↦ Attempt q (X i) (w i) (T i) (a i) (b i)) := by
  have start := invoke (t := a) test hx hl seed arg h.fst hT
  let C := fun i ↦ q (X i) (w i) (a i) (T i) = true
  refine branchAct (C := C) (actCongr start (fun i ↦ by simp [C])) ?_ ?_
  · let π := Subtype.val (p := C)
    exact positiveCode (X := fun i ↦ X (π i)) (w := fun i ↦ w (π i)) (T := fun i ↦ T (π i))
      test (fun i ↦ hx (π i)) (fun i ↦ hl (π i))
      (seed.pull π) (arg.pull π) (hT.pull π) (h.pull π) (hk.pull π)
      (fun i ↦ hw (π i)) (fun i ↦ i.property)
  let π := Subtype.val (p := fun i ↦ ¬C i)
  have u := seed.pull π
  have out := Binary.map u u fun D _ ↦ (Run.yes D).both ((Run.no D).both (Run.no D))
  refine ⟨_,out,fun i ↦ ⟨_,_,rfl,rejected (hw (π i)) ?_,
    MatchesPlan.rejected i.property⟩⟩
  have he := test.good (w (π i)) _ (hx (π i)) (a (π i)) (T (π i))
  dsimp only [π] at he
  rwa [Bool.eq_false_iff.mpr i.property] at he

end GroupOptimization.TrimodularIP.UnitBox.Recovery
