import GeneralDeltaIP.Clique.Case
import GeneralDeltaIP.Minimum.Assembly
import GeneralDeltaIP.Cap.Duality

/-! # Separating the two clique cases of the distance theorem -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary Cap Saturation

theorem cases_iff : Cases := by
  constructor
  · intro h
    constructor
    · intro D g hD _ _
      obtain ⟨a,ha⟩ := h D (by omega)
      exact ⟨5,a,le_rfl,fun L hL _ _ ↦ ha L (rho_le_iff.mp hL)⟩
    · intro D p g hD _ _ _
      obtain ⟨a,ha⟩ := h D (by omega)
      exact ⟨a,fun L hL _ _ _ ↦ ha L (rho_le_iff.mp hL)⟩
  · rintro ⟨present,excluded⟩
    by_contra h
    obtain ⟨D,g,hD,hg,hp,hf⟩ := Minimum.obstructionFamily h
    obtain ⟨p,a,hp',ha⟩ := present D g hD hg hp
    obtain ⟨b,hb⟩ := excluded D p g hD hp' hg hp
    obtain ⟨ι,i,L,hL,hU⟩ := hf (a+b+1)
    obtain ⟨hd,_,hc⟩ := hU (modTwo L) (by simp)
    change a + b + 1 ≤ d₂ L at hd
    have h₁ : ¬ HasMinor (modTwo L) (gradient p) :=
      fun hm ↦ absurd (ha L hL.1 hc hm) (by omega)
    have h₂ : ¬ HasMinor (dual (modTwo L)) (gradient p) := by
      intro hm
      have := ha (dual L) (by rw [rho_dual]; exact hL.1)
        (by rw [modTwo_dual]; exact hc.dual) (by rwa [modTwo_dual])
      rw [d₂_dual] at this
      omega
    have := hb L hL.1 hc h₁ h₂
    omega

theorem reduction : Reduction :=
  fun covers joins excluded ↦ cases_iff.mpr ⟨largeCase covers joins,excluded⟩

end GroupOptimization.GeneralDeltaIP.Clique
