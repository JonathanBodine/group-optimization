import GeneralDeltaChallenges.TerminalLarge
import GeneralDeltaIP.TerminalInterface.Results
import GeneralDeltaIP.TerminalUnblocked.Planes
import GeneralDeltaIP.TerminalFive.Results
import GeneralDeltaIP.TerminalFiveTraces.Results

/-! # Transferring the selected boundary edges to the public side -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terminal

open Finset Matrix Module Binary Function Clique Relations Block
open scoped Classical

variable {K : Type} [AddCommGroup K] [Module (ZMod 2) K]
    {E M V : Type} {S X Y : Set K} {Q B : Submodule (ZMod 2) K}
    {t : K →ₗ[ZMod 2] Bits M} {x y : K}
    {h : K →ₗ[ZMod 2] Bits (M ⊕ V)} {U : Set (M ⊕ V)}
    {N W : Type} {v : K →ₗ[ZMod 2] Bits N} {w d : K}

theorem Split.left_lower [Fintype K] (cut : Split S X Y Q B) :
    rk (whole X B) < rk (whole S Q) := by
  have sub : B ≤ lin X := cut.meet.le.trans inf_le_left
  rw [whole,sup_eq_right.mpr sub]
  exact lt_of_not_ge fun le ↦ cut.left (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_mono cut.sub).trans le_sup_right) le)

theorem Split.right_lower [Fintype K] (cut : Split S X Y Q B) (w d : K) :
    rk (whole (Y ∪ five B w d) Q) < rk (whole S Q) := by
  have sub : lin (five B w d) ≤ whole Y Q :=
    (Submodule.span_le.mpr (show five B w d ⊆ (B : Set K) from fun _ hz ↦ hz.1)).trans
      (cut.meet.le.trans inf_le_right)
  have ys : Y ⊆ S := by rw [cut.rest]; exact Set.sdiff_subset
  have eq : whole (Y ∪ five B w d) Q = whole Y Q := by
    rw [whole,lin,Submodule.span_union,← sup_assoc]
    exact sup_eq_left.mpr sub
  rw [eq]
  exact lt_of_not_ge fun le ↦ cut.right (Submodule.eq_of_le_of_finrank_le
    (sup_le_sup le_rfl (Submodule.span_mono ys)) le)

theorem twoSides : TwoSides := by
  intro K _ _ _ M _ S X Y Q B t pub tr st cut large ih
  obtain ⟨N,iN,v,face⟩ := cutInterface S X Y Q B t pub tr st cut
  have smaller : rk (whole X B) ≤ rk (whole S Q) - 1 := by
    have := cut.left_lower; omega
  have draw := ih X B v smaller face.pub face.traces face.strong
  obtain ⟨W,iW,h,inj,acts,edges⟩ := draw
  have sk : Sketch X B v h := ⟨inj,acts,edges⟩
  obtain ⟨w,sp⟩ := fourWord X B v face
  have repeated := twoMatchings X B v h face sk cut.rank (cut.meet.le.trans inf_le_left) large w sp
  obtain ⟨d,choice⟩ := chooseFive X Q B w cut.rank sp.1 sp.2.1 repeated
  exact ⟨N,iN,v,w,d,face,sp,choice,⟨W,iW,h,inj,acts,edges⟩,
    fiveTraces S X Y Q B t v w d tr cut face sp choice,cut.right_lower w d⟩

end GroupOptimization.GeneralDeltaIP.Terminal
