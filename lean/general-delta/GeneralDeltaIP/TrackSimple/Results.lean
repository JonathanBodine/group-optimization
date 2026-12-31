import GeneralDeltaChallenges.TrackQuotient

/-! # Suppressing loops and parallel edges of a quotient graph -/

namespace GroupOptimization.GeneralDeltaIP.Tracks

open scoped Classical

/-- Index the surviving edges by unordered endpoint pairs. A representative
of each pair supplies the orientation and an edge of the original graph. -/
theorem simplify : Simplify := by
  intro E V W _ a z q
  let A := {e : E | q (a e) ≠ q (z e)}
  let endpoints : A → Sym2 W := fun e ↦ s(q (a e), q (z e))
  let F := ↥(Set.range endpoints)
  have rep (i : F) : ∃ e : A, endpoints e = i.val := i.property
  choose e hit using rep
  let l : F → W := fun i ↦ q (a (e i))
  let r : F → W := fun i ↦ q (z (e i))
  refine ⟨F,inferInstance,l,r,⟨fun i ↦ (e i).property,?_⟩,?_,?_⟩
  · intro i j eq
    apply Subtype.ext
    rw [← hit i,← hit j]
    exact Sym2.eq_iff.mpr eq
  · exact fun i ↦ ⟨e i,Or.inl ⟨rfl,rfl⟩⟩
  intro t ne
  let i : F := ⟨endpoints ⟨t,ne⟩,Set.mem_range_self _⟩
  exact ⟨i,Sym2.eq_iff.mp (hit i).symm⟩

end GroupOptimization.GeneralDeltaIP.Tracks
