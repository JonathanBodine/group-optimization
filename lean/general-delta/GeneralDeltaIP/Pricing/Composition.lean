import GeneralDeltaChallenges.Pricing
import GeneralDeltaIP.Program.Basic
import GeneralDeltaIP.Reduction.Structural

/-! # Charging the single short pricing query

The dispatch follows the argument in `TrimodularIP.SingleCall.Once.byMeasured`.
The bound on both dimensions and register width of an active question is
needed before applying the binary-time solver. All computations here run on
Paper II's integer machine.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program
open scoped Classical

variable {D g a Δ : ℕ}

/-- Execute the inner solver only on the active branch. The other branch
passes the no-result marker through unchanged. -/
theorem BinarySolverAt.answer {Ω : Type} {E : Env Ω} {b : Ω → ℕ}
    {Q : Ω → Option Center.Data} (solve : BinarySolverAt D g a)
    (hq : Act E (fun i ↦ message (Q i))) (hb : Time E.N b)
    (hfit : ∀ i, fits D g a (b i) (Q i)) :
    Computes E (fun i ↦ reply (Q i)) := by
  let C := fun i ↦ ∃ J, Q i = some J
  let payload := fun i ↦ match Q i with
    | none => Value.bit false
    | some J => J.input
  have data : Act E (fun i ↦ .pair (.bit (decide (C i))) (payload i)) := by
    refine actCongr hq fun i ↦ ?_
    cases he : Q i <;> simp [C,payload,he,message,noResult,withResult]
  refine branchAct (C := C) data.fst ?_ ?_
  · choose J hJ using fun i : {i // C i} ↦ show ∃ J, Q i.val = some J from i.property
    have valid (i : {i // C i}) : fits D g a (b i.val) (some (J i)) :=
      hJ i ▸ hfit i.val
    have input : Act (E.on C) (fun i ↦ (J i).input) := by
      refine actCongr (actOn data.snd C) fun i ↦ ?_
      simp [payload,hJ i]
    have dim : Time (E.on C).N (fun i ↦ (J i).size + (J i).input.width) :=
      (hb.pull Subtype.val).mono fun i ↦ (valid i).2
    obtain ⟨p,d,e,run⟩ := solve
    obtain ⟨v,hv,ok⟩ := subroutine input dim fun i ↦ run (J i) (valid i).1
    refine ⟨v,hv,fun i ↦ ?_⟩
    change reply (Q i.val) (v i)
    rw [hJ i]
    exact ok i
  · refine ⟨_,actOn hq (fun i ↦ ¬ C i),fun i ↦ ?_⟩
    change reply (Q i.val) (message (Q i.val))
    cases he : Q i.val with
    | none => rfl
    | some J => exact (i.property ⟨J,he⟩).elim

/-- The outer running time does not depend on the width of the original
input. In particular the continuation cannot inspect a free oracle reply. -/
theorem ShortReductionAt.compose (reduction : ShortReductionAt Δ a)
    (solve : BinarySolverAt Δ Δ a) : DistanceSolverAt Δ a := by
  obtain ⟨pre,post,d,e,d',e',k,run⟩ := reduction
  apply Program.finish
  intro Ω E I arg valid
  choose Q fitsQ before after using fun i ↦ run (I i) (valid i).1 (valid i).2
  have dim := (indexBound arg.fst.len).add (indexBound arg.snd.snd.len)
  obtain ⟨u,hu,he⟩ := subroutine arg dim before
  have data := actCongr hu he
  obtain ⟨v,hv,hv'⟩ := solve.answer (Q := Q) data ((dim.add (.const 2)).pow k) fitsQ
  exact subroutine (arg.pair hv) dim fun i ↦ after i _ (hv' i)

/-- Only the diagonal choice D = g = Δ of the two upper bounds is used. -/
theorem distanceSolver_of_binary (reduction : ShortReduction)
    (solve : BinarySolver) : DistanceSolver :=
  fun D hD a ↦ (reduction D hD a).compose (solve D D hD hD a)

/-- The three independent interfaces of the general proof. -/
theorem generalDelta_of_binary (structural : BoundedDistance)
    (reduction : ShortReduction) (solve : BinarySolver) : GeneralDelta :=
  generalDelta_of_boundedDistance structural (distanceSolver_of_binary reduction solve)

end GroupOptimization.GeneralDeltaIP.Pricing
