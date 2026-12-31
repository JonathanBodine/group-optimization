import GeneralDeltaChallenges.StarCode
import GeneralDeltaIP.SignLiftUnit.Results
import GeneralDeltaIP.Saturation.RankLoss

/-! # Recognizing signed equality by reduction modulo two -/

namespace GroupOptimization.GeneralDeltaIP.StarCode

open Module Binary Cap Saturation

theorem transfer : Transfer := by
  classical
  intro E _ L cap live e f
  constructor
  · intro same
    let S : Set E := {e,f}
    let i : S := ⟨e,by simp [S]⟩
    let j : S := ⟨f,by simp [S]⟩
    have line : project (modTwo L) S ≤ Submodule.span (ZMod 2) {(1 : S → ZMod 2)} := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := mem_project.mp hv
      refine Submodule.mem_span_singleton.mpr ⟨u e,?_⟩
      funext t
      change u e * 1 = u t.val
      rw [mul_one]
      rcases t with ⟨t,ht⟩
      rcases Set.mem_insert_iff.mp ht with rfl | h
      · rfl
      exact (same u hu).trans (congrArg u (Set.mem_singleton_iff.mp h).symm)
    have nz : (1 : S → ZMod 2) ≠ 0 := fun h ↦ one_ne_zero (congrFun h i)
    have small := (Submodule.finrank_mono line).trans_eq (finrank_span_singleton nz)
    have loss := rank_loss_le_log_of_atMost (rho_le_iff.mp cap) S
    rw [Nat.log_one_right] at loss
    obtain ⟨y,hy,ne⟩ := live e
    obtain ⟨x,hx,unit⟩ := SignLift.unitLift L cap y hy
    have left := unit e
    have right := unit f
    rw [ite_eq_right ne] at left
    rw [← same y hy,ite_eq_right ne] at right
    have liveX : restrictCoords ℚ S x ≠ 0 := by
      intro h
      have eq : x e = 0 := congrFun h i
      rcases left with h | h <;> simp [h] at eq
    have span : Submodule.span ℚ {restrictCoords ℚ S x} = project L S := by
      apply Submodule.eq_of_le_of_finrank_le
      · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_project.mpr ⟨x,hx,rfl⟩))
      rw [finrank_span_singleton liveX]
      omega
    have mult (u) (hu : u ∈ L) : ∃ t : ℚ, t * x e = u e ∧ t * x f = u f := by
      have mem : restrictCoords ℚ S u ∈ project L S := mem_project.mpr ⟨u,hu,rfl⟩
      rw [← span,Submodule.mem_span_singleton] at mem
      obtain ⟨t,ht⟩ := mem
      exact ⟨t,congrFun ht i,congrFun ht j⟩
    have sign : x e = x f ∨ x e = -x f := by
      rcases left with h | h <;> rcases right with g | g <;> simp [h,g]
    rcases sign with h | h
    · left
      intro u hu
      obtain ⟨t,he,hf⟩ := mult u hu
      rw [← he,← hf,h]
    right
    intro u hu
    obtain ⟨t,he,hf⟩ := mult u hu
    rw [← he,← hf,h,mul_neg]
  intro rel y hy
  obtain ⟨x,hx,rfl⟩ := mem_modTwo.mp hy
  change (x e : ZMod 2) = x f
  rcases rel with h | h
  · have eq : (x e : ℚ) = x f := h _ hx
    rw [Int.cast_injective eq]
  have eq : (x e : ℚ) = - (x f : ℚ) := h _ hx
  rw [← Int.cast_neg] at eq
  rw [Int.cast_injective eq,Int.cast_neg]
  exact (show ∀ b : ZMod 2, -b = b by decide) _

end GroupOptimization.GeneralDeltaIP.StarCode
