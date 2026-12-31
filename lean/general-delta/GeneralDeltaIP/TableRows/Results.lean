import GeneralDeltaChallenges.TableMerge

/-! # Counting joint errors and realizing a list of correction rows -/

namespace GroupOptimization.GeneralDeltaIP.TableEdit

open Module Relations Function Finset
open scoped Classical

/-- A joint error is determined by one element of each error space. -/
theorem fewErrors : FewErrors := by
  intro E I J _ _ g k bound
  let T := Set.range (fun i j ↦ entry (g j) i)
  have inside (x : T) (j : J) : x.val j ∈ LinearMap.range (g j) := by
    obtain ⟨_,i,rfl⟩ := x
    exact ⟨Pi.single i 1,rfl⟩
  let code : T → ∀ j, LinearMap.range (g j) := fun x j ↦ ⟨_,inside x j⟩
  have inj : Injective code := fun _ _ eq ↦
    Subtype.ext (funext fun j ↦ congrArg Subtype.val (congrFun eq j))
  let inst (j : J) : Fintype (LinearMap.range (g j)) :=
    Fintype.ofSurjective (g j).rangeRestrict (by rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩)
  have count (j : J) : Fintype.card (LinearMap.range (g j)) ≤ 2 ^ k := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2),ZMod.card]
    exact Nat.pow_le_pow_right (by decide) (bound j)
  rw [← Nat.card_coe_set_eq]
  apply (Nat.card_le_card_of_injective code inj).trans
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simpa only [prod_const,card_univ] using
    (prod_le_prod (s := univ) (fun j _ ↦ count j))

/-- The image of the correction map lies in the span of the distinct rows. -/
theorem rowMap : RowMap := by
  intro E I _ c
  let f : Chart I E := ∑ i : I, (LinearMap.proj i).smulRight (c i)
  have apply (x : Bits I) : f x = ∑ i, x i • c i := by
    simp [f,LinearMap.sum_apply]
  refine ⟨f,?_,?_⟩
  · intro i
    rw [entry,apply,sum_eq_single_of_mem i (mem_univ _)]
    · simp
    intro j _ ne
    simp [ne]
  have span : LinearMap.range f ≤ Submodule.span (ZMod 2) (Set.range c) := by
    rintro _ ⟨x,rfl⟩
    rw [apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  have : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (Set.range c)) :=
    Module.Finite.span_of_finite _ (Set.finite_range c)
  exact (Submodule.finrank_mono span).trans (finrank_span_le_ncard _ (Set.finite_range c))

end GroupOptimization.GeneralDeltaIP.TableEdit
