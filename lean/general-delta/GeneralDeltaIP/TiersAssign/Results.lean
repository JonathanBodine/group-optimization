import GeneralDeltaChallenges.Tiers

/-! # Assigning heights by the deepest separator containing each vertex -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

theorem assign : Assign := by
  classical
  intro V P R A l chain
  let contains (v : V) (i : ℕ) := i = 0 ∨ v ∈ R i ∪ A i
  let d (v : V) := Nat.findGreatest (contains v) l
  have bound (v) : d v ≤ l := Nat.findGreatest_le _
  have mem (v) (pos : 0 < d v) : v ∈ R (d v) ∪ A (d v) := by
    have h : contains v (d v) :=
      Nat.findGreatest_spec (Nat.zero_le l) (show contains v 0 from Or.inl rfl)
    exact h.resolve_left pos.ne'
  have lower (v i) (le : i ≤ l) (h : v ∈ R i ∪ A i) : i ≤ d v :=
    Nat.le_findGreatest le (show contains v i from Or.inr h)
  let f (v : V) := 2 * d v + if d v = 0 ∨ v ∈ R (d v) then 0 else 1
  have bounds (v) : 2 * d v ≤ f v ∧ f v ≤ 2 * d v + 1 := by
    unfold f
    split <;> omega
  refine ⟨f,?_,?_,?_,?_⟩
  · intro v hv
    have zero : d v = 0 := by
      by_contra ne
      have pos := Nat.pos_of_ne_zero ne
      exact Set.disjoint_left.mp (chain.start _ pos (bound v)) hv (mem v pos)
    simp [f,zero]
  · intro v
    have := bound v
    have := bounds v
    omega
  · intro i pos le
    ext v
    change f v = 2 * i ↔ v ∈ R i
    constructor
    · intro eq
      have h := bounds v
      have same : d v = i := by omega
      by_contra out
      simp [f,same,pos.ne',out] at eq
    intro hv
    have ge := lower v i le (Or.inl hv)
    have same : d v = i := by
      by_contra ne
      have gt : i < d v := by omega
      exact Set.disjoint_left.mp (chain.apart i pos le) hv
        (chain.before i _ pos gt (bound v) (mem v (pos.trans gt)))
    simp [f,same,hv]
  intro i pos le v
  have h := bounds v
  constructor
  · intro gt
    by_cases same : d v = i
    · have inside := mem v (by omega)
      rw [same] at inside
      exact inside.resolve_left fun hv ↦ by simp [f,same,hv] at gt
    have lt : i < d v := by omega
    exact chain.before i _ pos lt (bound v) (mem v (pos.trans lt))
  intro hv
  have ge := lower v i le (Or.inr hv)
  by_cases same : d v = i
  · have out := Set.disjoint_right.mp (chain.apart i pos le) hv
    simp [f,same,pos.ne',out]
  omega

end GroupOptimization.GeneralDeltaIP.Tiers
