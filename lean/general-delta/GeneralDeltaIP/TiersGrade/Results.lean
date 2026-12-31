import GeneralDeltaChallenges.TiersStack
import GeneralDeltaIP.TiersEdge.Results

/-! # Edges cannot jump over a page boundary -/

namespace GroupOptimization.GeneralDeltaIP.Tiers

private theorem high {V : Type} {l i : ℕ} {P : Set V} {R A : ℕ → Set V} {f : V → ℕ}
    (height : Height P R A l f) (pos : 0 < i) (hi : i ≤ l)
    {v : V} (mem : v ∈ A i ∪ R i) : 2*i ≤ f v := by
  rw [← height.equal i pos hi] at mem
  rcases mem with inside | rim
  · exact ((height.after i pos hi v).mpr inside).le
  exact le_of_eq (Eq.symm rim)

theorem grade : Grade := by
  intro E V F m l a b H p c d q R A f stack height e he i
  by_cases pos : 0 < i
  · by_cases hi : i ≤ l+1
    · obtain ⟨k,y,g,s,eq,page⟩ := stack.pages i pos hi
      obtain ⟨_,fringe,ends⟩ := (divide page).1
      rw [eq] at ends
      constructor
      · intro lt
        by_contra! gt
        have h := ends (fringe ⟨he,Or.inr ((height.after i pos hi _).mp gt)⟩)
        exact lt.not_ge (high height pos hi h.2.1)
      intro lt
      by_contra! gt
      have h := ends (fringe ⟨he,Or.inl ((height.after i pos hi _).mp gt)⟩)
      exact lt.not_ge (high height pos hi h.2.2)
    have := height.bound (a e)
    have := height.bound (b e)
    omega
  omega

theorem before : Before := by
  rintro E V l a b H L P R A f height sub i pos hi e ⟨he,low⟩
  have lower {v : V} (hv : v ∈ A i ∪ R i) :=
    high height pos (hi.trans (Nat.le_succ l)) hv
  refine ⟨sub he,fun h ↦ ?_⟩
  exact low.elim (fun lt ↦ lt.not_ge (lower h.2.1)) (fun lt ↦ lt.not_ge (lower h.2.2))

end GroupOptimization.GeneralDeltaIP.Tiers
