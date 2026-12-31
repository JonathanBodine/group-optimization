import GeneralDeltaChallenges.PartnersBound
import GeneralDeltaIP.PartnersRepair.Results

/-! # A pair of neighboring sites retains neighboring partners -/

namespace GroupOptimization.GeneralDeltaIP.Partners

open Filter Roles

theorem stays : Stays := by
  intro h k M faithfulM regularM X A i b
  obtain ⟨P,obs⟩ := obtainModel A
  have loc := regularM obs
  obtain ⟨d,side⟩ : ∃ d : Bool, face P i (!d) = b := by
    by_cases eq : first P i = b
    · exact ⟨true,eq⟩
    exact ⟨false,by cases h : first P i <;> cases b <;> simp [face,h] at eq ⊢⟩
  obtain ⟨j,adj,hit⟩ := faithfulM obs loc i d
  obtain ⟨r,step,next⟩ : ∃ r : ℤ, (r = -1 ∨ r = 1) ∧
      consecutive P d (shift i 1) (shift j r) := by
    rcases Roles.adjacent obs loc d i j adj with left | right
    · exact ⟨-1,.inl rfl,left⟩
    exact ⟨1,.inr rfl,right⟩
  have other := exactPartner _ faithfulM obs loc _ _ d next
  have stable (u : Role A) (s : ℤ) (e : Bool) : face P (shift u s) e = face P u e := by
    have bit := (nearFacts obs u _ (equivalences.2.2.2 u s)).2.2.1
    simp only [face,bit]
  rw [stable,stable,side] at other
  rw [side] at hit
  filter_upwards [hit, other, j.room 0, (shift j r).room 0] with x left right room room'
  have here := site_val (A.world x) (j.idx x) room.1.le (by omega)
  have there := site_val (A.world x) ((shift j r).idx x) room'.1.le (by omega)
  simp only [shift, applyMate] at left right there
  rw [keeps, left, right]
  refine ⟨rfl, ?_⟩
  simp only
  omega

end GroupOptimization.GeneralDeltaIP.Partners
