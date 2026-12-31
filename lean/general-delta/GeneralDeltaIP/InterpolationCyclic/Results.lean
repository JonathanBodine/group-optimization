import GeneralDeltaIP.InterpolationCyclic.Basic
import GeneralDeltaIP.RepairRoute.Results

/-! # The pointwise table tests suffice at a disk interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair

variable {I J E M L : Type} {A B C O K : Set I} {D R S T : Set J}
    {x y z : Bits I} {m n k r s t b : ℕ} {f g : J → Bits I} {U V W : Space I}

theorem cyclicRank : CyclicRank := by
  rintro E I _ a b S n p Q k disk ⟨W,H,δ,coord,alt⟩
  rcases eitherLimit Q W H (cyclic n) δ k coord alt with h|h
  · exact Or.inl (h.section ⟨_,rfl⟩)
  exact Or.inr ⟨disk,h⟩

theorem cyclicJoin : CyclicJoin := by
  intro E I _ _ a b S n p Q k disk outside inv test U
  rcases cyclicRank a b S n p Q k disk test with vertex|⟨_,gap⟩
  · have even := (coeffBasics Q Sᶜ).2.1 inv
    obtain ⟨W,join,cost⟩ := vertexJoin a b p S Q _ outside (evenRepair _ _ even vertex)
    exact ⟨dual U,W,.inr rfl,join,cost⟩
  have even : EvenMarks (gaps Q (cyclic n)) := by
    rintro _ ⟨x,_,rfl⟩
    exact (cycleLaws n).2.1 (marks E _ x)
  obtain ⟨W,join,cost⟩ := diskJoin a b S n p Q _ disk outside (evenRepair _ _ even gap)
  exact ⟨U,W,.inl rfl,join,cost⟩

end GroupOptimization.GeneralDeltaIP.Interpolation
