import GeneralDeltaChallenges.ReturnTest
import GeneralDeltaIP.ExteriorCommute.Results
import GeneralDeltaIP.ExteriorPin.Results

/-! # Replaying observations on the retained physical labels -/

namespace GroupOptimization.GeneralDeltaIP.ReturnTest

open Relations Block PairRepair Exterior Transport Strip Function

private theorem replay {E F M J : Type} (T : Relations.Rel E M) (D A B P : Set E)
    (u : F → E) (j : J → F) (keep : kept A B P u) :
    observe T (finalPins D A B P)ᶜ (u ∘ j) =
      observe (actual T A P u) (u ⁻¹' (finalPins D A B P)ᶜ) j := by
  rw [observe,observe,Set.preimage_compl,compl_compl,compl_compl]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨mem,pin⟩ := mem_cut.mp hx
    have early : x ∈ center T (Sum.inl '' (A ∩ P)) := by
      refine mem_cut.mpr ⟨mem,?_⟩
      rintro _ ⟨e,he,rfl⟩
      exact pin _ ⟨e,Or.inr he.2,rfl⟩
    refine ⟨_,mem_cut.mpr ⟨⟨x,early,rfl⟩,?_⟩,?_⟩
    · rintro _ ⟨e,he,rfl⟩
      exact pin _ ⟨u e,he,rfl⟩
    funext a
    cases a <;> rfl
  rintro ⟨y,hy,rfl⟩
  obtain ⟨⟨x,hx,rfl⟩,pin⟩ := mem_cut.mp hy
  obtain ⟨mem,early⟩ := mem_cut.mp hx
  refine ⟨x,mem_cut.mpr ⟨mem,?_⟩,?_⟩
  · rintro _ ⟨e,he,rfl⟩
    by_cases hit : e ∈ Set.range u
    · obtain ⟨i,rfl⟩ := hit
      exact pin _ ⟨i,he,rfl⟩
    rcases keep.2 hit with old | omitted
    · exact early _ ⟨e,old,rfl⟩
    rcases he with h | h
    · exact (h.2 (Or.inr omitted.1)).elim
    · exact (omitted.2 h).elim
  funext a
  cases a <;> rfl

theorem reindex : Reindex := by
  intro E F M N J T v D A B P q u inj dis keep
  have hit (i : J) : q i ∈ Set.range u := by
    by_contra out
    apply Set.disjoint_left.mp dis (Set.mem_range_self i)
    rcases keep.2 out with left | right
    · exact Or.inl left.1
    · exact Or.inr right.1
  choose j eq using hit
  have comp : u ∘ j = q := funext eq
  have one : Injective j := fun i l same ↦ inj
    ((eq i).symm.trans ((congrArg u same).trans (eq l)))
  refine ⟨j,one,comp,?_⟩
  rw [← comp,commute,commute,replay T D A B P u j keep]

theorem vertex : Vertex := by
  intro E F M N J _ _ _ _ _ T v D A B P q u e inj dis keep small
  obtain ⟨j,one,_,eq⟩ := reindex T v D A B P q u inj dis keep
  rw [eq]
  exact observeVertex _ _ j e one (restrictVertex v _ e small)

theorem both : Both := by
  intro E F J _ _ _ m n T i v D A B P q u e spec inj dis keep small
  obtain ⟨j,one,_,eq⟩ := reindex T v D A B P q u inj dis keep
  rw [eq]
  exact observeBoth _ _ j e one (restrictBoth i v _ e spec small)

end GroupOptimization.GeneralDeltaIP.ReturnTest
