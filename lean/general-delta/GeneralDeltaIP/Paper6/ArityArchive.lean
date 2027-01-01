import GeneralDeltaChallenges.Paper6ArityArchive
import GeneralDeltaIP.Paper6.ArityKernelCode

/-! # Batched output including all private pivots and both trace matrices -/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit

open Finset Matrix Function Polyhedra Binary PortMinor Charts
open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates
open TrimodularIP.Program TrimodularIP.Margin
open PathTest (points)
open scoped Classical

variable {Ω : Type} {E : Env Ω} {src : Ω → Value} {p k n d v : Ω → ℕ}
  {T : ∀ i, Mat ℤ (p i) (n i)} {A : ∀ i, Mat ℤ (d i) (n i)}
  {U : ∀ i, Wing (v i) (n i)}

theorem archiveCode {m : Ω → ℕ} {R : ∀ i, Network (m i) (n i) (v i)}
    (seed : Binary src (fun _ ↦ Seed.seed true)) (arg : Binary src (fun i ↦ (R i).data))
    (valid : ∀ i j, ((R i).piece j).Valid) :
    ∃ D : ∀ i, Archive (R i), Binary src (fun i ↦ (D i).data) ∧ ∀ i, (D i).Valid := by
  let key := Binary.arg (fun i : Steps n ↦ src i.1) (fun i ↦ .idx i.2.val)
  have input := key.fst.seq (arg.pull Sigma.fst)
  have fresh := key.fst.seq (seed.pull Sigma.fst)
  have wing := Binary.map fresh (input.snd.snd.pair key.snd)
    (z := fun i ↦ Value.pair (.idx ((R i.1).size i.2)) ((R i.1).piece i.2).data)
    fun _ h ↦ by
      have entry := h.fst.get (i := fun i ↦ i.2) h.snd
      exact entry.fst.len.both entry.snd
  obtain ⟨k,e,data,h⟩ := chartCode (U := fun i : Steps n ↦ (R i.1).piece i.2)
    (bitData_iff.mpr (fresh.pair wing)) (fun i ↦ valid i.1 i.2)
  exact ⟨fun i ↦ ⟨fun j ↦ k ⟨i,j⟩,fun j ↦ e ⟨i,j⟩⟩,
    arg.pair (Binary.tab arg.snd.snd.len (bitData_iff.mp data)),fun i j ↦ h ⟨i,j⟩⟩

theorem completeCode : CompleteCode := by
  intro Ω src k h m n B data ready
  obtain ⟨v,R,code,ok⟩ := batchCode (B := B) data ready
  have seed := (bitData_iff.mp data).fst
  have arg := bitData_iff.mp code
  let key := Binary.arg (fun i : Steps k ↦ src i.1) (fun i ↦ .idx i.2.val)
  have fresh := key.fst.seq (seed.pull Sigma.fst)
  have input := key.fst.seq (arg.pull Sigma.fst)
  have item := Binary.map fresh (input.pair key.snd)
    (z := fun i ↦ (R i.1 i.2).data) fun _ h ↦ h.fst.get (i := fun i ↦ i.2) h.snd
  obtain ⟨D,out,spec⟩ := archiveCode (R := fun i : Steps k ↦ R i.1 i.2)
    fresh item (fun i ↦ (ok i.1 i.2).charts)
  exact ⟨v,R,fun i j ↦ D ⟨i,j⟩,bitData_iff.mpr (Binary.tab arg.len out),
    fun i j ↦ ⟨ok i j,spec ⟨i,j⟩⟩⟩

end GroupOptimization.GeneralDeltaIP.Paper.S6.Arity.Local.Explicit
