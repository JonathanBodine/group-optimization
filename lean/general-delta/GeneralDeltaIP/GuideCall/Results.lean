import GeneralDeltaChallenges.Guided
import GeneralDeltaIP.Pricing.ReplicateData

/-! # Replicating the comparison and calling the guided solver

The guide and equation matrices share the block address calculation.
The caller supplies the bound on the replicated equation instance and
receives its ordinary pricing reply.
-/

namespace GroupOptimization.GeneralDeltaIP.Pricing

open GroupSFM GroupSFM.Machine GroupConstrainedIP Certificates TrimodularIP.Program

/-- Pass the comparison alongside the equation data in a larger program. -/
theorem GuidedAt.call {D g k a : ℕ} (solve : GuidedAt D g k a)
    {Ω : Type} {E : Env Ω} {J : Ω → Center.Data} {h : Ω → ℕ}
    {T : ∀ i, Matrix (Fin (h i)) (Fin (J i).n) ℤ}
    (arg : Act E (fun i ↦ (J i).input))
    (guide : Act E (fun i ↦ .integerMatrix (T i)))
    (ok : ∀ i, Guided D g k a (J i) (T i))
    (time : Time E.N (fun i ↦ (J i).size + (J i).input.width)) :
    Computes E (fun i v ↦ reply (some (J i)) v) := by
  obtain ⟨q,d,e,run⟩ := solve
  exact subroutine (arg.pair guide) time fun i ↦ run (J i) (T i) (ok i)

/-- Copy each comparison row in the same coordinate order as replicateAct,
including the single pinned copy for a zero-width coordinate. -/
theorem guideAct {Ω : Type} {E : Env Ω} {m h : Ω → ℕ} {w : ∀ i, Fin (m i) → ℕ}
    {T : ∀ i, Matrix (Fin (h i)) (Fin (m i)) ℤ}
    (seed : Act E (fun _ ↦ Seed.seed true))
    (hw : Act E (fun i ↦ widths (w i)))
    (arg : Act E (fun i ↦ .integerMatrix (T i))) :
    Act E (fun i ↦ .integerMatrix ((T i).submatrix id (Lattice.Bits.label (w i)))) := by
  refine mapAct seed (hw.pair arg) fun _ g ↦ ?_
  refine g.snd.len.vec fun _ r hj ↦ ?_
  exact repeatCode (g.fst.pull r) ((g.snd.pull r).get (i := fun j ↦ j.2) hj)

end GroupOptimization.GeneralDeltaIP.Pricing
