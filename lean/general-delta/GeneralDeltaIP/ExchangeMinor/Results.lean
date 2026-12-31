import GeneralDeltaChallenges.ExchangeMinor
import GeneralDeltaIP.ExchangeLabels.Results
import GeneralDeltaIP.GridRead.Results
import GeneralDeltaIP.GridOpp.Dual

/-! # Dual pinning and zero extension on a selected list of steps -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Binary Function Replication Subdivision
open scoped Classical

theorem select_injective {E J : Type} {D : E → ℕ} {f : E} {s : J → Fin (D f+1)}
    (inj : Injective s) : Injective (select D f s) := by
  have full := (labels (V := Unit) D f).2.1
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (Sum.inl.inj (full (a₁ := .inl i) (a₂ := .inl j) h))
  · cases full (a₁ := .inl i) (a₂ := .inr (s j)) h
  · cases full (a₁ := .inr (s i)) (a₂ := .inl j) h
  exact congrArg Sum.inr (inj (Sum.inr.inj (full (a₁ := .inr (s i)) (a₂ := .inr (s j)) h)))

theorem minorStep : MinorStep := by
  intro F E J _ _ _ D L H f s inj
  have m : HasMinor (dual L)
      (copies (off F (Steps D) ℚ (dual L) H) (Sum.inr ∘ select D f s)) := by
    refine (Grid.readMinor _ _).mpr ⟨Sum.inl '' H,Sum.inr ∘ select D f s,
      Sum.inr_injective.comp (select_injective inj),?_,rfl⟩
    rintro i ⟨j,_,eq⟩
    cases eq
  simpa only [dual_dual,exchange] using m.dual

theorem stepWord : StepWord := by
  intro F E J _ _ _ D L H f s inj x hx
  let g := select D f s
  have gi : Injective g := select_injective inj
  let y : Steps D → ℚ := ∑ j, Pi.single (g j) (x j)
  have atLabel (i) : y (g i) = x i := by
    simp [y,Pi.single_apply,gi.eq_iff,-Fintype.sum_sum_type]
  have pair (w : Steps D → ℚ) : w ⬝ᵥ y = (w ∘ g) ⬝ᵥ x := by
    simp only [y,dotProduct,Finset.sum_apply,Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [Pi.single_apply]
  have kept (i) : y (other D f i) = x (.inl i) := atLabel (.inl i)
  refine ⟨y,?_,funext kept,?_⟩
  · rw [← dual_dual (copies L Sum.inr)]
    apply mem_dual.mpr
    intro w hw
    let t : F ⊕ Steps D → ℚ := Sum.elim 0 w
    have lift : t ∈ off F (Steps D) ℚ (dual L) H := by
      refine ⟨mem_dual.mpr ?_,LinearMap.mem_ker.mpr ?_⟩
      · intro v hv
        have eq := mem_dual.mp hw _ (mem_copies.mpr ⟨v,hv,rfl⟩)
        simpa [dotProduct,Fintype.sum_sum_type,t,read_apply] using eq
      funext i
      obtain ⟨_,j,_,rfl⟩ := i
      rfl
    exact (pair w).trans (mem_dual.mp hx _ ⟨t,lift,rfl⟩)
  have total : (∑ i, y i) = ∑ j, x j := by
    simpa [dotProduct] using pair (fun _ ↦ 1)
  let e := Equiv.ofBijective _ (labels (V := Unit) D f).2
  have sums := (e.sum_comp y).trans total
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at sums
  change (∑ i, y (other D f i)) + (∑ i, y (onPath D f i)) = _ at sums
  simp only [kept] at sums
  exact add_left_cancel sums

end GroupOptimization.GeneralDeltaIP.PathExchange
