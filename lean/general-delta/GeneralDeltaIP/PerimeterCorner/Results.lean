import GeneralDeltaChallenges.PerimeterMetric
import GeneralDeltaIP.PerimeterRegion.Results
import GeneralDeltaIP.PerimeterIsolate.Results

/-! # Encoding unusable sites by side, depth and distance from an end -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks Wall

private def recorded {r h : ℕ} (P : Site r) (c : CornerCode h) :=
  depth c.1 P = c.2.1.val ∧
    along c.1 P = if c.2.2.1 then length r c.1 - c.2.2.2.val else c.2.2.2.val

private theorem record {r h : ℕ} (P : Site r) (bad : P ∉ usable r h) :
    ∃ c : CornerCode h, recorded P c := by
  change ¬ ∀ e, depth e P + 2 ≤ stripWidth h →
    12 ≤ along e P ∧ along e P + 12 ≤ length r e at bad
  push Not at bad
  obtain ⟨e,shallow,fail⟩ := bad
  let d : Fin (stripWidth h + 1) := ⟨depth e P,by omega⟩
  by_cases near : along e P < 12
  · exact ⟨(e,d,false,⟨along e P,by omega⟩),rfl,rfl⟩
  have bound : along e P ≤ length r e := by
    have point := (wallPoints r).1 P
    unfold Point at point
    unfold along length
    split_ifs <;> omega
  have small : length r e - along e P < 13 := by omega
  refine ⟨(e,d,true,⟨length r e - along e P,small⟩),rfl,?_⟩
  exact (Nat.sub_sub_self bound).symm

theorem fewCorners : FewCorners := by
  intro r h size
  obtain ⟨_,wide,room,_⟩ := thresholds h r size
  constructor
  · have point : Point r 2 1 := by
      unfold Point
      omega
    obtain ⟨P,px,py⟩ := (wallPoints r).2.1 _ _ point
    refine ⟨P,?_⟩
    intro good
    have depthP : depth ⟨false,false⟩ P + 2 ≤ stripWidth h := by
      change row P + 2 ≤ stripWidth h
      omega
    have far : 12 ≤ col P := (good _ depthP).1
    omega
  let S := (usable r h)ᶜ
  choose code spec using fun P : S ↦ record P.val (h := h) P.property
  rw [← Nat.card_coe_set_eq, ← Nat.card_eq_fintype_card]
  apply Nat.card_le_card_of_injective code
  intro P Q same
  have p := spec P
  rw [same] at p
  exact Subtype.ext (coordinates (code Q).1 P.val Q.val (p.1.trans (spec Q).1.symm)
    (p.2.trans (spec Q).2.symm))

end GroupOptimization.GeneralDeltaIP.Perimeter
