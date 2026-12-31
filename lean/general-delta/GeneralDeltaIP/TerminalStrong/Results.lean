import GeneralDeltaChallenges.TerminalStrong
import GeneralDeltaIP.CoreFind.Active
import GeneralDeltaIP.Pricing.Size
import GeneralDeltaIP.PathSize.Results

namespace GroupOptimization.GeneralDeltaIP.Terminals

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open RecoverRegular
open scoped Classical

open private register_size from GeneralDeltaIP.Pricing.Size

private theorem requestTime {Ω : Type} {N s n : Ω → ℕ} {b : ℕ}
    {M : ∀ i, Matrix (Fin (s i)) (Fin (n i)) ℤ}
    (rows : Time N s) (cols : Time N n) (bound : ∀ i j k, |M i j k| ≤ (b : ℤ)) :
    Time N (fun i ↦ size (Gain.matrixRequest (M i) (.bit false))) := by
  have row := (cols.add cols).add (.const 1)
  have words : Time N (fun i ↦ (Value.integerMatrix (M i)).words) := by
    simp only [Value.integerMatrix, Value.words, Value.integerVector, Value.rats_words,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact ((rows.mul row).add rows).add (.const 1)
  have mat : Time N (fun i ↦ size (.integerMatrix (M i))) :=
    words.add ((Small.const (b.size + 2)).mono fun i ↦
      Finset.sup_le fun j _ ↦ Value.rats_width fun k ↦ register_size (bound i j k))
  exact PathSize.pair (.const _) (PathSize.pair (PathSize.idx cols)
    (PathSize.pair mat (.const _)))

private theorem convert (small : Shorten) {D a : ℕ} {P : Gain.Encoding}
    (bits : Gain.ConvertAt (Gain.closeDisplay a) P D)
    {Ω : Type} {E : Env Ω} {r n : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ capSource (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i)) ≤ D) (near : ∀ i, d₂ (Cap.rowSpace (H i)) ≤ a) :
    Computes E (fun i ↦ P (n i) (Cap.rowSpace (H i))) := by
  have reduced : Computes E (fun i y ↦
      ∃ (s : ℕ) (M : Matrix (Fin s) (Fin (n i)) ℤ),
        y = capSource M ∧ s ≤ n i ∧ LinearIndependent ℚ (overQ M).row ∧
        (∀ j k, |M j k| ≤ (D.factorial * D : ℕ)) ∧ Cap.rowSpace M = Cap.rowSpace (H i)) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg fun _ data ↦ ?_
    obtain ⟨s,M,code,ok⟩ := small D (H := H) data cap
    exact ⟨_,code,fun i ↦ ⟨s i,M i,rfl,ok i⟩⟩
  obtain ⟨_,code,ok⟩ := reduced
  choose s M eq dim indep bound same using ok
  have data := actCongr code eq
  have input : Act E (fun i ↦ Gain.matrixRequest (M i) (.bit false)) :=
    data.fst.pair (data.snd.fst.pair (data.snd.snd.pair (Act.bool arg.fst.fst false)))
  have cols := indexBound arg.snd.fst
  have scale := requestTime (M := M) (cols.mono dim) cols bound
  obtain ⟨q,d,e,run⟩ := bits
  refine subroutine (q := q) (d := d) (e := e) input scale fun i ↦ ?_
  rw [← same i]
  exact run (M i) (.bit false) (indep i) (by rw [same]; exact cap i)
    (by rw [same]; exact near i)

private structure Task (D a : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace H) ≤ D
  near : d₂ (Cap.rowSpace H) ≤ a

variable {D a : ℕ}

private def Task.dim (i : Task D a) := i.r + i.n
private def Task.src (i : Task D a) := capSource i.H

private theorem Task.words : Time (@Task.dim D a) (fun i ↦ i.src.words) := by
  have r : Time (@Task.dim D a) Task.r := Small.base.mono fun _ ↦ Nat.le_add_right ..
  have n : Time (@Task.dim D a) Task.n := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  simp only [Task.src,capSource,OddPivot.input,Value.integerMatrix,Value.words,
    Value.integerVector,Value.rats_words,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul]
  exact ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)

theorem strongOfBitsOf (small : Shorten) : StrongOfBits := by
  intro D a P bits
  let E := make (@Task.dim D a) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := convert small bits (H := @Task.H D a) arg Task.cap Task.near
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim D a) (src := Task.src)
    (h := Task.words) (accept := fun i ↦ P i.n (Cap.rowSpace i.H)) data ok
  exact ⟨q,d,e,fun {_ _} H cap near ↦ run ⟨_,_,H,cap,near⟩⟩

end GroupOptimization.GeneralDeltaIP.Terminals
