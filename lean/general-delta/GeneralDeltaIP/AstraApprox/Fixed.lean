import GeneralDeltaChallenges.AstraApproximation
import GeneralDeltaIP.TerminalShorten.Results
import GeneralDeltaIP.TerminalStrong.Results
import GeneralDeltaIP.SignSize.Results

/-! # Theorem B. Strong running time with fixed cap, including the comparison matrix. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Fixed

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open GroupConstrainedIP.Certificates TrimodularIP.Program TrimodularIP.Margin RecoverRegular

open private register_size from GeneralDeltaIP.Pricing.Size

private theorem shortTime {Ω : Type} {N s n : Ω → ℕ} {b : ℕ}
    {M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (rows : Time N s) (cols : Time N n) (bound : ∀ i j k, |M i j k| ≤ (b : ℤ)) :
    Time N (fun i ↦ size (capSource (M i))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (Value.integerMatrix (M i)).words) := by
    simp only [Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((rows.mul row).add rows).add (.const 1)
  have mat : Time N (fun i ↦ size (.integerMatrix (M i))) :=
    words.add ((Small.const (b.size + 2)).mono fun i ↦
      Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ register_size (bound i j k))
  exact PathSize.pair (.const _) (PathSize.pair (PathSize.idx cols) mat)

private theorem convert {c D : ℕ} (bits : BitRun Request.src (Request.accept c))
    {Ω : Type} {E : Env Ω} {u : Ω → Request}
    (arg : Act E (fun i ↦ (u i).src)) (cap : ∀ i, Cap.rho (u i).L ≤ D) :
    Computes E (fun i ↦ Request.accept c (u i)) := by
  let n i := (u i).n
  let H i := (u i).H
  have reduced : Computes E (fun i y ↦
      ∃ (s : ℕ) (M : Matrix (Fin s) (Fin (n i)) ℤ),
        y = capSource M ∧ s ≤ n i ∧ LinearIndependent ℚ (overQ M).row ∧
        (∀ j k, |M j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace M = Cap.rowSpace (H i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst.fst arg.fst fun _ data ↦ ?_
    obtain ⟨s,M,code,ok⟩ := Terminals.shorten D (H := H) data cap
    exact ⟨_,code,fun i ↦ ⟨s i,M i,rfl,ok i⟩⟩
  obtain ⟨_,code,ok⟩ := reduced
  choose s M eq dim indep bound same using ok
  have data := actCongr code eq
  let v (i : Ω) : Request := ⟨n i,s i,_,M i,(u i).T,(u i).tu⟩
  have inp : Act E (fun i ↦ (v i).src) := data.pair arg.snd
  have rows := indexBound arg.snd.len
  have cols := indexBound arg.fst.snd.fst
  have mat := SignTable.ternaryTime (B := fun i ↦ (u i).T) rows cols (by
    intro i j k
    obtain ⟨a,ha⟩ := (u i).tu.apply j k
    rw [← ha]
    cases a <;> decide)
  have t : Time E.N (fun i ↦ size (v i).src) :=
    PathSize.pair (shortTime (M := M) (cols.mono dim) cols bound) mat
  obtain ⟨q,d,e,run⟩ := bits
  refine subroutine (q := q) (d := d) (e := e) inp t fun i ↦ ?_
  have h := run (v i)
  have eqL : (v i).L = (u i).L := same i
  unfold Request.accept at *
  rw [eqL] at h
  exact h

private theorem words (D : ℕ) :
    Time (fun i : {u : Request // Cap.rho u.L ≤ D} ↦ i.val.dim)
      (fun i ↦ i.val.src.words) := by
  let Ω := {u : Request // Cap.rho u.L ≤ D}
  let N (i : Ω) := i.val.dim
  have r : Time N (fun i ↦ i.val.r) := Small.base.mono fun _ ↦ by unfold N Request.dim; omega
  have n : Time N (fun i ↦ i.val.n) := Small.base.mono fun _ ↦ by unfold N Request.dim; omega
  have a : Time N (fun i ↦ i.val.a) := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Request.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  have first := ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)
  exact (first.add (((a.mul row).add a).add (.const 1))).add (.const 1)

theorem strong {c : ℕ} (h : BitRun Request.src (Request.accept c)) : UniformAt c := by
  refine ⟨h,fun D _ ↦ ?_⟩
  let Ω := {u : Request // Cap.rho u.L ≤ D}
  let N (i : Ω) := i.val.dim
  let src (i : Ω) := i.val.src
  let E := make N src (words D)
  have arg : Act E src := Act.arg _ rfl
  obtain ⟨y,data,ok⟩ := convert h (u := fun i : Ω ↦ i.val) (D := D) arg Subtype.property
  obtain ⟨q,d,e,run⟩ := Act.finish (N := N) (src := src) (h := words D)
    (accept := fun i ↦ Request.accept c i.val) data ok
  exact ⟨q,d,e,fun u cap ↦ run ⟨u,cap⟩⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Fixed
