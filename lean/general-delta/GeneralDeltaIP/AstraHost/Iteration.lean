import GeneralDeltaIP.AstraHost.Storage

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Astra.Host

open Matrix Module GroupSFM GroupSFM.Machine GroupConstrainedIP
open Polyhedra IP GroupConstrainedIP.Certificates TrimodularIP.Margin TrimodularIP.Program
open scoped Classical

/-! # Running repeated absorption in a single counted loop -/

namespace Code

variable {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {r : ∀ u, Round (m u)}

theorem iterate (hc : SP E (fun u ↦ (r u).C.code)) :
    SP E (fun u ↦ ((r u).iter (r u).C.d).C.code) := by
  have d : SP E (fun u ↦ .idx (r u).C.d) := hc.fst.snd.fst.len
  let n := fun u ↦ (r u).C.d
  let R (i : Steps n) := (r i.1).iter i.2.val
  let N (i : Steps n) := E.N i.1
  have a := fun i : Steps n ↦ (r i.1).bound i.2.val
  have k : Time N (fun i ↦ i.2.val) := (d.idx_time.pull Sigma.fst).mono fun i ↦ i.2.isLt.le
  have dm : Time N (fun i ↦ (r i.1).C.p + (r i.1).C.d) :=
    (hc.snd.fst.len.idx_time.add d.idx_time).pull Sigma.fst
  have cp : Time N (fun i ↦ (R i).C.p) :=
    dm.mono fun i ↦ (Nat.le_add_right ..).trans_eq (a i).1
  have cd : Time N (fun i ↦ (R i).C.d) :=
    dm.mono fun i ↦ (Nat.le_add_left ..).trans_eq (a i).1
  have hn : Time N (fun i ↦ (r i.1).C.n + 2*i.2.val) :=
    (hc.fst.fst.idx_time.pull Sigma.fst).add ((Small.const 2).mul k)
  have cn : Time N (fun i ↦ (R i).C.n) := hn.mono fun i ↦ (a i).2.1
  have ct : Time N (fun i ↦ (R i).C.t) :=
    ((hc.snd.snd.snd.snd.snd.len.idx_time.pull Sigma.fst).add k).mono fun i ↦ (a i).2.2.1
  have ce : Time N (fun i ↦ (R i).C.e) :=
    ((hc.snd.snd.snd.snd.fst.len.idx_time.pull Sigma.fst).add (k.mul hn)).mono
      fun i ↦ (a i).2.2.2.2
  have hm := (terminals (B := fun u ↦ (r u).C.toBoard) hc.fst).idx_time.pull
    (Sigma.fst : Steps n → Ω)
  have limited := Limited.config (r := R) hm cp ce cd cn ct
  refine d.fold (s := fun u i ↦ ((r u).iter i).C.code) hc
    ⟨limited.1,(Small.const 4).mono limited.2⟩ ?_
  intro D _ _ prev
  exact round (r := R) prev

end Code

end GroupOptimization.GeneralDeltaIP.Astra.Host
