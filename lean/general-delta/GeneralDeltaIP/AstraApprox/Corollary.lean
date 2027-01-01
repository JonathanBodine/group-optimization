import GeneralDeltaChallenges.AstraApproximation
import GeneralDeltaIP.AstraApprox.Recovery
import GeneralDeltaIP.RegularFromCap.Results

/-! # Corollary 3.2. Passing the recovered matrix from A to B. -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Approx.Corollary

open Matrix IP GroupConstrainedIP GroupSFM GroupSFM.Machine
open scoped Classical

open Finset Module Function Binary Saturation DisplayTree Shore
open Terminals (Frame)
open RecoverRegular BinaryCode GroupConstrainedIP.Certificates TrimodularIP.Program


private theorem recoverAt {D a C : ℕ} (alg : TUAt a C) {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ capSource (H i))) (cap : ∀ i, Cap.AtMost (Cap.rowSpace (H i)) D)
    (near : ∀ i, d₂ (Cap.rowSpace (H i)) ≤ a) :
    Computes E (fun i ↦ comparison (modTwo (Cap.rowSpace (H i))) C) := by
  have reduced : Computes E (fun i y ↦
      ∃ A : Matrix (Fin (overQ (H i)).rank) (Fin (n i)) (ZMod 2),
        y = matrix A ∧ space A = modTwo (Cap.rowSpace (H i))) := by
    refine Gain.Reading.Core.chooseAct arg.fst arg.snd fun _ data ↦ ?_
    obtain ⟨A,code,eq⟩ := saturatedCode D (H := H) data cap
    exact ⟨_,code,fun i ↦ ⟨A i,rfl,eq i⟩⟩
  obtain ⟨_,data,spec⟩ := reduced
  choose A enc span using spec
  have binary := actCongr data enc
  have input : Act E (fun i ↦ SignTable.source (A i)) :=
    arg.fst.pair (arg.snd.fst.pair binary)
  have bound := (indexBound binary.len).add (indexBound arg.snd.fst)
  obtain ⟨q,d,e,run⟩ := alg
  refine subroutine (q := q) (d := d) (e := e) input bound fun i ↦ ?_
  rw [← span]
  exact run (A i) (by rw [span]; exact near i)

private structure Task (D a : ℕ) where
  r : ℕ
  n : ℕ
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.AtMost (Cap.rowSpace H) D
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

theorem weaken {n : ℕ} {L : Rational n} {v K : ℕ} (h : v ≤ K) {y : Value}
    (ok : answer L v y) : answer L K y := by
  obtain ⟨R,q,out,dist,cap,dy,hq,valid,rfl⟩ := ok
  exact ⟨R,q,out,dist.trans (Nat.pow_le_pow_left h _),
    cap.trans (Nat.pow_le_pow_right (by decide) h),dy,hq.trans h,valid,rfl⟩

theorem boundedOf : BoundedApproximation := by
  intro c _ alg D C pos near
  obtain ⟨a,_,bound,tu⟩ := near
  let E := make (@Task.dim D a) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := recoverAt tu (H := @Task.H D a) arg Task.cap Task.near
  choose p M real dist eq using ok
  have mat := actCongr data eq
  let req (i : Task D a) : Request := ⟨i.n,i.r,p i,i.H,M i,(real i).1⟩
  have inp : Act E (fun i ↦ (req i).src) := arg.pair mat
  have t : Time E.N (fun i ↦ (req i).dim) :=
    ((indexBound arg.snd.fst).add (indexBound arg.snd.snd.len)).add (indexBound mat.len)
  obtain ⟨q,d,b,run⟩ := alg.2 D pos
  obtain ⟨y,code,result⟩ := subroutine inp t (P := fun i ↦ Request.accept c (req i))
    fun i ↦ run (req i) (Cap.rho_le_iff.mpr i.cap)
  have done (i : Task D a) : answer (Cap.rowSpace i.H) (c * (C + Nat.log 2 D)) (y i) :=
    weaken (Nat.mul_le_mul_left c (Nat.add_le_add (dist i)
      (Nat.log_mono_right (Cap.rho_le_iff.mpr i.cap)))) (result i)
  obtain ⟨q,d,b,run⟩ := Act.finish (N := @Task.dim D a) (src := Task.src)
    (h := Task.words) (accept := fun i ↦ answer (Cap.rowSpace i.H) (c * (C + Nat.log 2 D))) code done
  refine ⟨q,d,b,?_⟩
  intro n r H cap
  exact run ⟨r,n,H,Cap.rho_le_iff.mp cap,bound _ _ cap (.inl
    ⟨_,_,.refl,Equiv.refl _,Replication.copies_id _⟩)⟩

end GroupOptimization.GeneralDeltaIP.Astra.Approx.Corollary
