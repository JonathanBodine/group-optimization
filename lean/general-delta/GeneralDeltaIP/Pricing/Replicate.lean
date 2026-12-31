import GeneralDeltaIP.Pricing.ReplicateData
import GeneralDeltaIP.Lattice.Replicate

/-! # Decoding binary answers by consecutive sums

The addresses agree with the query program. The answer dispatch follows
Paper II's `AnswerProjection.restore`, replacing the initial segment by
block sums. A correct answer never uses the unbounded branch, but the
program realizes the full function `Bits.recover`.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open IP GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open Lattice.Bits

variable {Ω : Type*} {E : Env Ω} {m : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}
    {y : ∀ i, Fin (total (w i)) → ℤ} {a : ∀ i, Answer (total (w i))}

/-- Tabulate each sum from its own block length and starting offset. -/
theorem collectCode (hw : SP E (fun i ↦ widths (w i)))
    (hy : SP E (fun i ↦ .integerVector (y i))) :
    SP E (fun i ↦ .integerVector (collect (w i) (y i))) := by
  refine hw.len.vec fun D l hj ↦ ?_
  simp only [collect, count, Function.comp_apply, Int.cast_sum]
  refine (blockCode (hw.pull l) hj).sumQ fun _ r hk ↦ ?_
  have pos := addressCode (hw.pull (r.trans l)) (hj.pull r) hk
  exact (hy.pull (r.trans l)).get (i := fun k ↦
    (enumerate (w k.1.1)).symm ⟨k.1.2, k.2⟩) pos

theorem collectAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) (hy : Act E (fun i ↦ .integerVector (y i))) :
    Act E (fun i ↦ .integerVector (collect (w i) (y i))) :=
  mapAct seed (hw.pair hy) fun _ h ↦ collectCode h.fst h.snd

theorem recoverCode (hw : SP E (fun i ↦ widths (w i))) (ha : SP E (fun i ↦ .ipAnswer (a i))) :
    SP E (fun i ↦ .ipAnswer (recover (w i) (a i))) := by
  have shape (i) : ∃ (b c : Bool) (x d : Fin (total (w i)) → ℤ),
      a i = if b then (if c then .unbounded x d else .optimal x) else .infeasible := by
    cases a i with
    | infeasible => exact ⟨false, false, 0, 0, rfl⟩
    | optimal x => exact ⟨true, false, x, 0, rfl⟩
    | unbounded x d => exact ⟨true, true, x, d, rfl⟩
  choose b c x d he using shape
  let payload := fun i ↦ if c i then Value.pair (.integerVector (x i)) (.integerVector (d i))
    else Value.integerVector (x i)
  have tagged : SP E (fun i ↦ .pair (.bit (b i))
      (if b i then .pair (.bit (c i)) (payload i) else .bit false)) :=
    ha.congr fun i ↦ by rw [he]; unfold payload; cases b i <;> cases c i <;> rfl
  apply tagged.fst.holds.branchOn
  · intro D l
    have data : SP D (fun i ↦ .pair (.bit (c i.val)) (payload i.val)) :=
      (tagged.snd.pull l).congr fun i ↦ ite_eq_left i.2
    apply data.fst.holds.branchOn
    · intro F t
      have pair : SP F (fun i ↦
          .pair (.integerVector (x i.val.val)) (.integerVector (d i.val.val))) :=
        (data.snd.pull t).congr fun i ↦ ite_eq_left i.2
      have point := collectCode (hw.pull (t.trans l)) pair.fst
      have ray := collectCode (hw.pull (t.trans l)) pair.snd
      exact ((Run.yes F).both ((Run.yes F).both (point.both ray))).congr fun i ↦ by
        rw [he, ite_eq_left i.1.2, ite_eq_left i.2]; rfl
    intro F t
    have vec : SP F (fun i ↦ .integerVector (x i.val.val)) :=
      (data.snd.pull t).congr fun i ↦ ite_eq_right i.2
    have point := collectCode (hw.pull (t.trans l)) vec
    exact ((Run.yes F).both ((Run.no F).both point)).congr fun i ↦ by
      rw [he, ite_eq_left i.1.2, ite_eq_right i.2]; rfl
  intro D l
  exact ((Run.no D).both (Run.no D)).congr fun i ↦ by rw [he, ite_eq_right i.2]; rfl

theorem recoverAct (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i))) (ha : Act E (fun i ↦ .ipAnswer (a i))) :
    Act E (fun i ↦ .ipAnswer (recover (w i) (a i))) :=
  mapAct seed (hw.pair ha) fun _ h ↦ recoverCode h.fst h.snd

end GroupOptimization.GeneralDeltaIP.Pricing
