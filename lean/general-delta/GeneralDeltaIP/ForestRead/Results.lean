import GeneralDeltaChallenges.ForestLocal

/-! # Reading endpoint signs and filling absent entries -/

namespace GroupOptimization.GeneralDeltaIP.ForestLift

open scoped Classical

theorem columns : Columns := by
  intro V E T a z ne X
  constructor
  · intro h
    let sign (e : E) (v : V) := if v ∈ live T then X e v else 1
    have signed (e v) (endpt : v = a e ∨ v = z e) : polarity (sign e v) := by
      unfold sign
      split
      next hv => simpa [hv,endpt] using h e v
      exact Or.inl rfl
    refine ⟨fun e ↦ sign e (a e),fun e ↦ sign e (z e),
      fun e ↦ signed e _ (Or.inl rfl),fun e ↦ signed e _ (Or.inr rfl),?_⟩
    funext e v
    by_cases hv : v ∈ live T
    · by_cases left : v = a e
      · subst v
        simp [incidence,sign,hv,ne e]
      by_cases right : v = z e
      · subst v
        simp [incidence,sign,hv,left]
      simpa [incidence,hv,left,right,eq_comm] using h e v
    simpa [incidence,hv,eq_comm] using h e v
  rintro ⟨x,y,hx,hy,rfl⟩ e v
  by_cases hv : v ∈ live T
  · by_cases left : v = a e
    · subst v
      simp [incidence,hv,ne e,hx e]
    by_cases right : v = z e
    · subst v
      simp [incidence,hv,left,hy e]
    simp [incidence,hv,left,right]
  simp [incidence,hv]

theorem adapt : Adapt := by
  intro V E T a z r x y valid hx hy
  let x' (e : E) := if a e ∈ live T then x e else y e
  let y' (e : E) := if z e ∈ live T then y e else x' e
  have sx (e) : polarity (x' e) := by unfold x'; split <;> [exact hx e; exact hy e]
  refine ⟨x',y',sx,?_,?_,?_⟩
  · intro e
    unfold y'
    split <;> [exact hy e; exact sx e]
  · intro e
    by_cases hz : z e ∈ live T
    · by_cases ha : a e ∈ live T
      · exact Or.inl ⟨ha,hz⟩
      exact Or.inr (by simp [x',y',ha,hz])
    exact Or.inr (by simp [y',hz])
  funext e
  unfold chart column
  congr 1
  · by_cases ha : a e ∈ live T
    · simp [x',ha]
    funext t
    simp [term,mark,valid.1 _ ha]
  by_cases hz : z e ∈ live T
  · simp [y',hz]
  funext t
  simp [term,mark,valid.1 _ hz]

end GroupOptimization.GeneralDeltaIP.ForestLift
