import GeneralDeltaIP.PairPricing.Branch

/-! # Combining offers indexed by the left block label

Every feasible word determines an index through the group tabulation.
The offer at that index bounds its cost, and every offered word is feasible.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Duo

open Matrix GroupSFM.Machine GroupConstrainedIP

variable {J : Base} {A : Duo J.n} {I : Box J.n} {c : Fin J.n → ℤ}
  {j : Fin J.L.m} {out : Value}

theorem Offer.candidate (h : Offer J A I c j out) : Panel.Candidate (n := J.n) out := by
  rcases h with h | ⟨x,he,_⟩
  · exact .inl h.1
  exact .inr ⟨x,he⟩

private theorem Offer.sound {x : Fin J.n → ℤ}
    (h : Offer J A I c j (withResult (.integerVector x))) : J.feasible I x := by
  rcases h with ⟨h,_⟩ | ⟨y,hy,hf,_⟩
  · cases h
  have eq := eq_of_heq (Value.vec.inj (Value.pair.inj hy).2).2
  have he : x = y := funext fun i ↦ Int.cast_injective (α := ℚ) (Value.rat.inj (congrFun eq i))
  exact he.symm ▸ hf

theorem combine {offers : Fin J.L.m → Value}
    (valid : ∀ j, Offer J A I c j (offers j)) (best : Panel.Best c offers out) :
    J.optimal I c out := by
  have cover (y : Fin J.n → ℤ) (hy : J.feasible I y) :
      ∃ j z, offers j = withResult (.integerVector z) ∧ c ⬝ᵥ z ≤ c ⬝ᵥ y := by
    obtain ⟨j,hj⟩ := J.L.e.surjective (label J.L.γ (A.keep false y))
    rcases valid j with h | ⟨z,hz,_,le⟩
    · exact (h.2 ⟨y,hy,hj.symm⟩).elim
    exact ⟨j,z,hz,le y hy hj.symm⟩
  rcases best with ⟨he,empty⟩ | ⟨x,i,he,hi,hb⟩
  · refine .inl ⟨he,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨j,z,hz,_⟩ := cover y hy
    cases (empty j).symm.trans hz
  · have hx : J.feasible I x := Offer.sound ((hi.trans he) ▸ valid i)
    refine .inr ⟨x,he,hx,fun y hy ↦ ?_⟩
    obtain ⟨j,z,hz,hle⟩ := cover y hy
    exact (hb j z hz).trans hle

end GroupOptimization.GeneralDeltaIP.Gain.Duo
