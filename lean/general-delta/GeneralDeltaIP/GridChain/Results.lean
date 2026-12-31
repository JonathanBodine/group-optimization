import GeneralDeltaIP.GridChain.Step

/-! # Numbering the exterior along a chain of tight cuts -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations
open scoped Classical

namespace Chain

variable {E : Type} {U : Space E} {S T A : Set E} {k : ℕ}

private theorem prepend {e : E} (f : E → ℕ) (inj : Set.InjOn f (insert e A ∪ T)ᶜ)
    (cuts : ∀ i, Tight U S T k (prefixSet (insert e A) T f i)) (ha : Tight U S T k A)
    (out : e ∉ A ∪ T) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  let g (x) := if x = e then 0 else f x + 1
  have later {x} (hx : x ∉ A ∪ T) (ne : x ≠ e) : x ∉ insert e A ∪ T := by
    rintro ((eq|xa)|xt)
    · exact ne eq
    · exact hx (.inl xa)
    exact hx (.inr xt)
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    by_cases xe : x = e <;> by_cases ye : y = e
    · exact xe.trans ye.symm
    · simp [g,xe,ye] at eq
    · simp [g,xe,ye] at eq
    exact inj (later hx xe) (later hy ye) (by simpa [g,xe,ye] using eq)
  rintro (_|i)
  · simpa [prefixSet] using ha
  have eq : prefixSet A T g (i+1) = prefixSet (insert e A) T f i := by
    ext x
    by_cases xe : x = e
    · subst x
      simp [prefixSet,g]
      exact .inr ⟨fun h ↦ out (.inl h),fun h ↦ out (.inr h)⟩
    simp [prefixSet,g,xe]
  rw [eq]
  exact cuts i

private theorem number [Fintype E] (con : Connects U S T k)
    (pairs : ∀ e ∉ S ∪ T, PairedCuts U S T k e) (A : Set E) (ha : Tight U S T k A) :
    ∃ g : E → ℕ, Set.InjOn g (A ∪ T)ᶜ ∧ ∀ i, Tight U S T k (prefixSet A T g i) := by
  rcases (A ∪ T)ᶜ.eq_empty_or_nonempty with empty|ne
  · refine ⟨fun _ ↦ 0,by simp [empty],fun i ↦ ?_⟩
    have eq : prefixSet A T (fun _ ↦ 0) i = A := by
      apply Set.union_eq_self_of_subset_right
      exact fun x hx ↦ (Set.notMem_empty x (empty.subset hx.1)).elim
    rwa [eq]
  obtain ⟨e,off,step⟩ := advance con pairs ha ne
  have less : (insert e A ∪ T)ᶜ.ncard < (A ∪ T)ᶜ.ncard := by
    refine Set.ncard_lt_ncard ?_
    refine ⟨Set.compl_subset_compl.mpr (Set.union_subset_union_left T (Set.subset_insert e A)),?_⟩
    exact fun sub ↦ sub off (.inl (Set.mem_insert _ _))
  obtain ⟨f,inj,cuts⟩ := number con pairs (insert e A) step
  exact prepend f inj cuts ha off
termination_by (A ∪ T)ᶜ.ncard
decreasing_by assumption

end Chain

theorem chainCuts : ChainCuts := by
  intro E _ U S T k _ con ne pairs
  exact Chain.number con pairs S (Chain.start con ne pairs)

end GroupOptimization.GeneralDeltaIP.Grid
