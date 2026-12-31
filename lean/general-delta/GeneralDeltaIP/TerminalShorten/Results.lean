import GeneralDeltaChallenges.TerminalStrong
import GeneralDeltaIP.RegularFromCap.Saturated
import GeneralDeltaIP.Normal.Basic

/-! # Bounded generators from a greedy row basis

Select independent rows, then normalize a greedy column basis to a
factorial multiple of the identity. Exact division lets the machine
return the rational calculation directly as integral entries.
-/

namespace GroupOptimization.GeneralDeltaIP.Terminals

open Matrix GroupSFM GroupSFM.Machine GroupConstrainedIP RecoverRegular
open private independent sameRows from GeneralDeltaIP.RegularFromCap.Saturated

theorem shorten : Shorten := by
  intro D Ω E r n H data cap
  have full (i) : LinearIndependent ℚ (overQ (independent (H i))).row :=
    (sameRows (H i)).1
  have bound (i) : Cap.AtMost (Cap.rowSpace (independent (H i))) D := by
    rw [(sameRows _).2]
    exact Cap.rho_le_iff.mp (cap i)
  refine ⟨fun i ↦ (overQ (H i)).rank,fun i ↦ Normal.matrix D (full i),?_,fun i ↦ ?_⟩
  · have mat : SP E (fun i ↦ .mat (overQ (H i))) := data.snd.snd
    have ids := mat.greedyOrder mat.len.empty (fun _ ↦ rfl)
    have basis : SP E (fun i ↦ .mat (overQ (independent (H i)))) := mat.pickRows ids
    have tr := basis.transposed data.snd.fst
    have order := tr.greedyOrder tr.len.empty (fun i ↦ Normal.rank (full i))
    have pivot : SP E (fun i ↦ .mat (overQ (Normal.block (full i)))) := basis.pickColumns order
    have inv := pivot.invertQ fun i ↦ (Normal.unit (full i)).ne_zero
    have scaled := (inv.matrixMul basis data.snd.fst).matrixScale (Run.const E D.factorial).castQ
    exact data.fst.both (data.snd.fst.both (scaled.congr fun i ↦
      congrArg Value.mat (Normal.matrix_cast (full i) (bound i)).symm))
  have pres := Normal.presentation (full i) (bound i)
  exact ⟨(rank_le_card_width _).trans (Fintype.card_fin _).le,pres.1,
    Normal.matrix_bound (full i) (bound i),pres.2.trans (sameRows (H i)).2⟩

end GroupOptimization.GeneralDeltaIP.Terminals
