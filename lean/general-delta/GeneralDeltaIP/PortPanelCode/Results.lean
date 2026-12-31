import GeneralDeltaChallenges.PortPanel
import GeneralDeltaIP.ThreeRead.Results

/-! # Computing a lift through the panel matrices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortMap

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program ThreeRead Matrix
open scoped Classical

private theorem productAct {Ω : Type} {E : Env Ω} {r m n : Ω → ℕ}
    {A : ∀ i, Matrix (Fin (r i)) (Fin (m i)) ℤ}
    {B : ∀ i, Matrix (Fin (m i)) (Fin (n i)) ℤ}
    (seed : Act E (fun _ ↦ Seed.seed true)) (cols : Act E (fun i ↦ .idx (n i)))
    (a : Act E (fun i ↦ .integerMatrix (A i))) (b : Act E (fun i ↦ .integerMatrix (B i))) :
    Act E (fun i ↦ .integerMatrix (A i * B i)) := by
  refine mapAct seed (cols.pair (a.pair b)) fun D data ↦ ?_
  have left : SP D (fun i ↦ .mat (overQ (A i))) := data.snd.fst
  have right : SP D (fun i ↦ .mat (overQ (B i))) := data.snd.snd
  change SP D (fun i ↦ .mat (overQ (A i * B i)))
  exact (left.matrixMul right data.fst).congr fun i ↦ congrArg Value.mat Matrix.map_mul.symm

private theorem solve {h : ℕ} (b : ℕ) {Ω : Type} {E : Env Ω} {n N f r : Ω → ℕ}
    {F : ∀ i, Panel (n i) (N i) (f i)} {H : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ}
    (arg : Act E (fun i ↦ (F i).input (H i)))
    (cap : ∀ i, Cap.rho (Cap.rowSpace (H i * (F i).X)) ≤ h) :
    Computes E (fun i ↦ (F i).answer h b (H i)) := by
  have prod := productAct arg.fst.fst arg.snd.fst arg.fst.snd.snd arg.snd.snd.snd.fst
  have input : Act E (fun i ↦ RecoverRegular.capSource (H i * (F i).X)) :=
    arg.fst.fst.pair (arg.snd.fst.pair prod)
  have dim := (indexBound prod.len).add (indexBound arg.snd.fst)
  obtain ⟨_,_,_,run⟩ := automatic h b
  obtain ⟨out,code,ok⟩ := subroutine input dim fun i ↦ run _ (cap i)
  let C := fun i ↦ out i ≠ noResult
  have shape (i) : ∃ v, out i = .pair (.bit (decide (C i))) v := by
    rcases ok i with ⟨_,eq⟩|⟨_,_,eq⟩
    · exact ⟨.bit false,by rw [decide_eq_false (show ¬ C i from fun h ↦ h eq)]; exact eq⟩
    have yes : C i := by simp [C,eq,noResult,withResult]
    exact ⟨_,by rw [decide_eq_true yes]; exact eq⟩
  choose v enc using shape
  refine branchAct (C := C) (actCongr code enc).fst ?_ ?_
  · have got (i : {i // C i}) : ∃ (t : ℕ) (A : Matrix (Fin (N i.val)) (Fin t) ℤ),
        Answer h (RecoverGraph.limit b) (Cap.rowSpace (H i.val * (F i.val).X)) A ∧
        out i.val = withResult (.integerMatrix Aᵀ) := by
      obtain ⟨_,⟨t,A,rfl,hA⟩,eq⟩ := (ok i.val).resolve_left fun bad ↦ i.property bad.2
      exact ⟨t,A,hA,eq⟩
    choose t A good eq using got
    have raw := actCongr (actOn code C) eq
    have src := actOn arg C
    have back := productAct src.fst.fst src.fst.snd.fst raw.snd src.snd.snd.snd.snd
    exact ⟨_,raw.fst.pair (raw.snd.pair (src.snd.snd.fst.pair back)),
      fun i ↦ .inr ⟨_,A i,good i,rfl⟩⟩
  refine ⟨_,actOn code (fun i ↦ ¬ C i),fun i ↦ .inl ?_⟩
  rcases ok i.val with no|⟨_,_,eq⟩
  · exact no
  exact (i.property (by simp [C,eq,noResult,withResult])).elim

private structure Task (h : ℕ) where
  n : ℕ
  N : ℕ
  f : ℕ
  r : ℕ
  F : Panel n N f
  H : Matrix (Fin r) (Fin n) ℤ
  cap : Cap.rho (Cap.rowSpace (H * F.X)) ≤ h

variable {h : ℕ}

private def Task.dim (i : Task h) := i.n + i.N + i.f + i.r
private def Task.src (i : Task h) := i.F.input i.H
private def Task.accept (b : ℕ) (i : Task h) := i.F.answer h b i.H

private theorem Task.words : Time (@Task.dim h) (fun i ↦ i.src.words) := by
  have n : Time (@Task.dim h) Task.n := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have N : Time (@Task.dim h) Task.N := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have f : Time (@Task.dim h) Task.f := Small.base.mono fun i ↦ by unfold Task.dim; omega
  have r : Time (@Task.dim h) Task.r := Small.base.mono fun _ ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have wide := (N.add N).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have payload := ((n.add (.const 1)).add mat).add (.const 1)
  have cap := ((Small.const (Value.pair (.idx 1) (.rat 1)).words).add payload).add (.const 1)
  have M := ((f.mul row).add f).add (.const 1)
  have X := ((n.mul wide).add n).add (.const 1)
  have Y := ((N.mul row).add N).add (.const 1)
  have blocks := (M.add ((X.add Y).add (.const 1))).add (.const 1)
  simp only [Task.src,Panel.input,Panel.encode,RecoverRegular.capSource,OddPivot.input,
    Value.integerMatrix,Value.words,Value.integerVector,Value.rats_words,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (cap.add (((N.add (.const 1)).add blocks).add (.const 1))).add (.const 1)

theorem panelCode : PanelCode := by
  intro h b
  let E := make (@Task.dim h) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  obtain ⟨_,data,ok⟩ := solve b (F := @Task.F h) (H := @Task.H h) arg Task.cap
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.dim h) (src := Task.src)
    (h := Task.words) (accept := Task.accept b) data ok
  exact ⟨q,d,e,fun {_ _ _ _} F H cap ↦ run ⟨_,_,_,_,F,H,cap⟩⟩

end GroupOptimization.GeneralDeltaIP.PortMap
