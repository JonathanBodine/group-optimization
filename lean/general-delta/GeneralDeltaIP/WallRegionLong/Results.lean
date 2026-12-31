import GeneralDeltaChallenges.WallRegionBand
import GeneralDeltaIP.WallRegionBelt.Basic

/-! # Propagating a constant across overlapping annuli -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Tracks Wall

theorem longBelt : LongBelt := by
  intro r u c size deep w step
  unfold depth at deep
  have band (s : ℕ) (low : u ≤ s) (high : s ≤ 16*u) :
      ∃ b, ∀ v ∈ ring c (2*s) (6*s), w v = b := by
    have sub : ring c (2*s) (6*s) ⊆ ring c (2*u) (96*u) := by
      intro v hv
      simp only [ring,Set.mem_ofPred_eq,far,within,close] at hv ⊢
      omega
    exact belt r s c (by omega) (by unfold depth; omega) w
      (fun i left right ↦ step i (sub left) (sub right))
  obtain ⟨b,base⟩ := band u le_rfl (by omega)
  -- A point five radii to the right lies in both the current and the
  -- next annulus, so doubling the scale preserves the same constant.
  have grow (s : ℕ) (low : u ≤ s) (high : s ≤ 8*u)
      (known : ∀ v ∈ ring c (2*u) (6*s), w v = b) :
      ∀ v ∈ ring c (2*u) (6*(2*s)), w v = b := by
    obtain ⟨d,next⟩ := band (2*s) (by omega) (by omega)
    have point : Point r (col c + 5*s) (row c) := by
      unfold Point
      split_ifs <;> omega
    obtain ⟨p,hx,hy⟩ := (wallPoints r).2.1 _ _ point
    have same : d = b := by
      refine (next p ?_).symm.trans (known p ?_) <;>
        simp only [ring,Set.mem_ofPred_eq,far,within,close] <;> omega
    intro v hv
    by_cases near : far (6*s) c v
    · exact known v ⟨near,hv.2⟩
    refine (next v ⟨hv.1,?_⟩).trans same
    unfold far within close at near ⊢
    omega
  have h₂ := grow u le_rfl (by omega) base
  have h₄ := grow (2*u) (by omega) (by omega) h₂
  have h₈ := grow (2*(2*u)) (by omega) (by omega) h₄
  have h₁₆ := grow (2*(2*(2*u))) (by omega) (by omega) h₈
  refine ⟨b,?_⟩
  rwa [show 96*u = 6*(2*(2*(2*(2*u)))) by omega]

end GroupOptimization.GeneralDeltaIP.WallRegion
