import GroupOptimization.DeltaModularIP.Shared.ThreeRead.ThreeAuto
import GroupOptimization.DeltaModularIP.Shared.Actual.Program

/-! # Computing a signed lift that preserves additive triples -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Binary Cap Saturation Actual Subdivision
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates IP TrimodularIP.Program

private structure Task (h k : ℕ) where
  N : ℕ
  m : ℕ
  r : ℕ
  H : Matrix (Fin r) (Fin N) ℤ
  a : Fin N → Fin m
  z : Fin N → Fin m
  full : LinearIndependent ℚ (overQ H).row
  cap : rho (Cap.rowSpace H) ≤ h
  near : distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k

variable {h k : ℕ}

private def Task.size (i : Task h k) := i.N + i.m + i.r
private def Task.src (i : Task h k) := StarCode.pack i.H i.a i.z
private def Task.accept (i : Task h k) := result h k i.H

private theorem Task.words : Time (@Task.size h k) (fun i ↦ i.src.words) := by
  have n : Time (@Task.size h k) Task.N := Small.base.mono fun i ↦ by unfold Task.size; omega
  have m : Time (@Task.size h k) Task.m := Small.base.mono fun i ↦ by unfold Task.size; omega
  have r : Time (@Task.size h k) Task.r := Small.base.mono fun i ↦ Nat.le_add_left ..
  have row := (n.add n).add (.const 1)
  have mat := ((r.mul row).add r).add (.const 1)
  have labels := ((labelWords Task.a n m).add (labelWords Task.z n m)).add (.const 1)
  simp only [Task.src,StarCode.pack,Value.integerMatrix,Value.words,Value.integerVector,
    Value.rats_words,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact ((m.add (.const 1)).add ((mat.add labels).add (.const 1))).add (.const 1)

private theorem empty (i : Task h k) (zero : i.r = 0) : i.accept (.integerMatrix i.H) := by
  obtain ⟨p,s,A,eq,_,_,sol⟩ := emptyLift (D := h) (k := k) (d := 6)
    i.H i.a i.z (Fin.elim0 : Fin 0 → Fractions i.N) zero
  have mat := (Value.pair.inj eq).2
  have hp : p = 0 := (Value.vec.inj mat).1.symm.trans zero
  subst p
  refine ⟨_,A,mat,sol.simple,sol.root,?_,sol.near,sol.cap,sol.packing⟩
  intro j l r _ x hx
  rw [readings,Set.range_eq_empty,Submodule.span_empty] at hx
  rw [show x = 0 from hx]
  simp

private def Task.compiled (i : Task h k) (v : Value) :=
  ∃ b : ℕ, ∃ B : Fin b → Fractions i.N, v = listData B ∧
    tests (Cap.rowSpace i.H) ⊆ listed B ∧ allowed 6 i.H i.a i.z B

private theorem positive (sm : (
    open Module Function in
    open scoped Classical in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      ∀ w ∈ tests L, w ∈ dual L ∧ (touches a z w).card ≤ 6)) (dt : (
    open Module Function in
    open scoped Classical in
    ∀ {N : ℕ} (L U : Submodule ℚ (Fin N → ℚ)),
      respects L U ↔ ∀ w ∈ tests L, w ∈ dual U)) (cp : (
    open Module Function in
    open scoped Classical in
    ∀ {Ω : Type} {E : Env Ω} {r N : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ},
      SP E (fun i ↦ .idx (N i)) → SP E (fun i ↦ .integerMatrix (H i)) →
      ∃ (b : Ω → ℕ) (B : ∀ i, Fin (b i) → Fractions (N i)),
        (∀ i, b i ≤ N i ^ 3) ∧ SP E (fun i ↦ listData (B i)) ∧
          ∀ i, tests (Cap.rowSpace (H i)) ⊆ listed (B i) ∧ listed (B i) ⊆ insert 0 (tests (Cap.rowSpace (H i)))))
    {Ω : Type} {E : Env Ω} {t : Ω → Task h k}
    (arg : Act E (fun i ↦ (t i).src)) (pos : ∀ i, 0 < (t i).r) :
    Computes E (fun i ↦ (t i).accept) := by
  have seed := eqSeed arg.snd.fst (fun i ↦ (t i).full) pos
  have compiled : Computes E (fun i ↦ (t i).compiled) := by
    refine Gain.Reading.Core.chooseAct seed arg fun F data ↦ ?_
    obtain ⟨b,B,_,code,ok⟩ := cp data.snd.snd.fst.len data.snd.fst
    refine ⟨_,code,fun i ↦ ⟨b i,B i,rfl,(ok i).1,?_⟩⟩
    intro w hw
    rcases (ok i).2 hw with rfl|test
    · exact ⟨Submodule.zero_mem _,by simp [touches]⟩
    exact sm _ _ _ _ test
  obtain ⟨_,data,ok⟩ := compiled
  choose b B eq incl good using ok
  have lst : Act E (fun i ↦ listData (B i)) := actCongr data eq
  have dim := (((indexBound arg.snd.snd.fst.len).add (indexBound arg.fst)).add
    (indexBound arg.snd.fst.len)).add (indexBound lst.len)
  obtain ⟨_,_,_,run⟩ := liftProgram h k 6
  obtain ⟨_,out,done⟩ := subroutine (arg.pair lst) dim fun i ↦
    run (t i).H (t i).a (t i).z (B i) (t i).full (t i).cap (t i).near (good i)
  choose p s A enc _ _ sol using done
  refine ⟨_,(actCongr out enc).snd,fun i ↦ ⟨p i,A i,rfl,(sol i).simple,(sol i).root,?_,
    (sol i).near,(sol i).cap,(sol i).packing⟩⟩
  exact (dt _ _).mpr fun w hw ↦ (sol i).exactRelations w (incl i hw)

theorem computeOf (sm : (
    open Module Function in
    open scoped Classical in
    ∀ {N m : ℕ} (a z : Fin N → Fin m) (L : Submodule ℚ (Fin N → ℚ)),
      ∀ w ∈ tests L, w ∈ dual L ∧ (touches a z w).card ≤ 6)) (dt : (
    open Module Function in
    open scoped Classical in
    ∀ {N : ℕ} (L U : Submodule ℚ (Fin N → ℚ)),
      respects L U ↔ ∀ w ∈ tests L, w ∈ dual U)) (cp : (
    open Module Function in
    open scoped Classical in
    ∀ {Ω : Type} {E : Env Ω} {r N : Ω → ℕ} {H : ∀ i, Matrix (Fin (r i)) (Fin (N i)) ℤ},
      SP E (fun i ↦ .idx (N i)) → SP E (fun i ↦ .integerMatrix (H i)) →
      ∃ (b : Ω → ℕ) (B : ∀ i, Fin (b i) → Fractions (N i)),
        (∀ i, b i ≤ N i ^ 3) ∧ SP E (fun i ↦ listData (B i)) ∧
          ∀ i, tests (Cap.rowSpace (H i)) ⊆ listed (B i) ∧ listed (B i) ⊆ insert 0 (tests (Cap.rowSpace (H i))))) :
    open Module Function in
    open scoped Classical in
    ∀ h k, ∃ (q : ICode) (d e : ℕ),
      ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
        Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H) := by
  intro h k
  let E := make (@Task.size h k) Task.src Task.words
  have arg : Act E Task.src := Act.arg _ rfl
  let C := fun i : Task h k ↦ i.r = 0
  have proc : Computes E Task.accept := by
    refine branchAct (C := C) arg.snd.fst.len.empty ?_ ?_
    · exact ⟨_,actOn arg.snd.fst C,fun i ↦ empty i.val i.property⟩
    exact positive sm dt cp (t := fun i : {i // ¬ C i} ↦ i.val)
      (actOn arg (fun i ↦ ¬ C i)) (fun i ↦ Nat.pos_of_ne_zero i.property)
  obtain ⟨_,data,ok⟩ := proc
  obtain ⟨q,d,e,run⟩ := Act.finish (N := @Task.size h k) (src := Task.src)
    (h := Task.words) (accept := Task.accept) data ok
  exact ⟨q,d,e,fun {_ _ _} H a z full cap near ↦ run ⟨_,_,_,H,a,z,full,cap,near⟩⟩

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end

/-! # A signed approximation preserving every additive triple -/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Shared.ThreeRead

open Finset Matrix Module Function
open Binary Cap Saturation Actual Subdivision
open scoped Classical

theorem compute :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP IP in
    ∀ h k, ∃ (q : ICode) (d e : ℕ),
      ∀ {N m r : ℕ} (H : Matrix (Fin r) (Fin N) ℤ) (a z : Fin N → Fin m),
        LinearIndependent ℚ (overQ H).row → rho (Cap.rowSpace H) ≤ h →
        distance (modTwo (Cap.rowSpace H)) (tension (ZMod 2) a z) ≤ k →
        Runs q d e (N + m + r) (StarCode.pack H a z) (result h k H) := computeOf small detect compile

theorem automatic :
    open GroupSFM GroupSFM.Machine GroupConstrainedIP in
    ∀ h b, ∃ (q : ICode) (d e : ℕ),
      ∀ {r N : ℕ} (H : Matrix (Fin r) (Fin N) ℤ), rho (Cap.rowSpace H) ≤ h →
        Runs q d e (r+N) (RecoverRegular.capSource H) (answer h b H) := autoOf compute

end GroupOptimization.DeltaModularIP.Shared.ThreeRead

end
