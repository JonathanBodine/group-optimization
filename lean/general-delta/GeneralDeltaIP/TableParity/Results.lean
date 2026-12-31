import GeneralDeltaChallenges.TableBasis

/-! # Correcting mark parity at a single vertex -/

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open TableEdit Relations Module Finset
open scoped Classical

theorem parityFix : ParityFix := by
  intro F V I _ _ o p f id
  let total : Bits I →ₗ[ZMod 2] ZMod 2 :=
    ∑ v : V, (LinearMap.proj (Sum.inr v)).comp f
  let point : Bits (F ⊕ V) := Pi.single (.inr o) 1
  let g := f - total.smulRight point
  have same (x) (e) (ne : e ≠ Sum.inr o) : g x e = f x e := by
    simp [g,point,ne]
  refine ⟨g,fun x i ↦ (same x _ Sum.inl_ne_inr).trans (id x i),?_,?_,same⟩
  · rintro _ ⟨x,rfl⟩
    have eval : total x = ∑ v, f x (.inr v) := by
      unfold total
      rw [LinearMap.sum_apply]
      rfl
    change ∑ v, (f x (.inr v) - (total x • point) (.inr v)) = 0
    rw [sum_sub_distrib,← eval,sum_eq_single_of_mem o (mem_univ _)]
    · simp [point]
    intro v _ ne
    simp [point,ne]
  have sub : LinearMap.range (f - g) ≤ Submodule.span (ZMod 2) {point} := by
    unfold g
    rw [sub_sub_cancel]
    rintro _ ⟨x,rfl⟩
    exact Submodule.smul_mem _ (total x) (Submodule.subset_span (Set.mem_singleton point))
  have nz : point ≠ 0 := by
    intro h
    have := congrFun h (.inr o)
    simp [point] at this
  exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton nz)

end GroupOptimization.GeneralDeltaIP.PotentialTable
