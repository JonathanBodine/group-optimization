import GeneralDeltaChallenges.CylinderFace

/-! # Depth and corner labels of the concentric squares -/

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open SquareTest Grid

theorem spanEq : Span := by
  intro m d e a b s t hd he eq
  have lo : d ≤ clip d s := le_max_left _ _
  have hi : clip d s ≤ d.rev := max_le hd (min_le_left _ _)
  have low : e ≤ clip e t := le_max_left _ _
  have high : clip e t ≤ e.rev := max_le he (min_le_left _ _)
  simp only [Fin.le_def,Fin.val_rev] at hd he lo hi low high
  fin_cases a <;> fin_cases b <;>
    simp [face,Fin.ext_iff,Fin.val_rev] at eq ⊢ <;> omega

theorem coincide : Coincide := by
  intro m d a b s t hd eq
  have hs := (clip d s).isLt
  have ht := (clip d t).isLt
  simp only [Fin.lt_def,Fin.val_rev] at hd
  fin_cases a <;> fin_cases b <;>
    simp [face,cornerStep,Fin.ext_iff,Fin.val_rev] at eq ⊢ <;> omega

theorem allSlots : AllSlots := by
  rintro m ⟨d,i⟩
  change Rim m at i
  obtain ⟨⟨a,t⟩,rfl⟩ := finProdFinEquiv.surjective i
  exact ⟨a,t.castSucc,by simp [place,label,slot]⟩

end GroupOptimization.GeneralDeltaIP.Cylinder
