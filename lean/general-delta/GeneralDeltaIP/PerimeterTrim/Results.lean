import GeneralDeltaChallenges.PerimeterLocal
import GeneralDeltaIP.PerimeterMetric.Results

/-! # Discarding unusable sites and bounding the diameter of central parts -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks Wall

theorem trimCorners : TrimCorners := by
  intro F H r h D T q B size loc
  have interior : middle r ⊆ deep r h := by
    rintro P (insideP | centerP)
    · change inside P (r/4) at insideP
      change inside P (2 * spacing h)
      unfold inside at *
      omega
    exact central r h size centerP
  have good {P : Site r} (off : P ∉ B ∪ (usable r h)ᶜ) : P ∈ usable r h ∧ P ∉ B :=
    ⟨by_contra fun bad ↦ off (.inr bad),fun hit ↦ off (.inl hit)⟩
  refine ⟨loc.1,?_⟩
  rintro j ⟨_,mid,clear,u,rfl,meet⟩ P Q hp hq ⟨v,rfl,atP⟩ ⟨w,rfl,atQ⟩
  have near := loc.2 j u
  have left := near v ⟨(good clear).1,interior mid⟩ (good clear).2
    (good hp).1 (good hp).2 meet atP
  have right := near w ⟨(good clear).1,interior mid⟩ (good clear).2
    (good hq).1 (good hq).2 meet atQ
  unfold far within close at left right ⊢
  omega

end GroupOptimization.GeneralDeltaIP.Perimeter
