import GeneralDeltaChallenges.CarveHide
import GeneralDeltaIP.SurfaceIdentify.Results

/-! # Merging the dual faces across omitted edges -/

namespace GroupOptimization.GeneralDeltaIP.Carve

open Relations Faces

theorem forget : Forget := by
  rintro E V _ m a b H L p ⟨F,fin,live,c,d,q,wit⟩ sub
  obtain ⟨g,idn⟩ := Surface.representatives c d (H \ L)
  refine ⟨F,fin,live,g ∘ c,g ∘ d,g ∘ q,⟨?_,?_⟩⟩
  · intro z s
    have dot (x : Bits V) : Surface.word a b L x ⬝ᵥ z =
        Surface.word a b H x ⬝ᵥ L.indicator z := by
      apply Finset.sum_congr rfl
      intro e _
      change L.indicator (Clique.cuts a b x) e * z e =
        H.indicator (Clique.cuts a b x) e * L.indicator z e
      by_cases he : e ∈ L
      · simp [he,sub he]
      simp [he]
    have eq : cycle a b L p z s ↔ cycle a b H p (L.indicator z) s := by
      simp only [cycle,dot]
    rw [eq,wit.law]
    constructor
    · rintro ⟨f,edges,rfl⟩
      have fixed : f ∘ g = f := by
        apply idn.preserve
        intro e he
        have h := edges e he.1
        rw [Set.indicator_of_notMem he.2] at h
        exact add_right_cancel (h.trans (CharTwo.add_self_eq_zero (f (d e))).symm)
      refine ⟨f,?_,congrArg (fun u ↦ u ∘ q) fixed⟩
      intro e he
      change f (g (c e)) + f (g (d e)) = z e
      rw [show f (g (c e)) = f (c e) from congrFun fixed _,
        show f (g (d e)) = f (d e) from congrFun fixed _,edges e (sub he),
        Set.indicator_of_mem he]
    rintro ⟨f,edges,rfl⟩
    refine ⟨f ∘ g,?_,rfl⟩
    intro e he
    by_cases hl : e ∈ L
    · rw [Set.indicator_of_mem hl]
      exact edges e hl
    rw [Set.indicator_of_notMem hl,Function.comp_apply,Function.comp_apply,
      idn.pin e ⟨he,hl⟩,CharTwo.add_self_eq_zero]
  intro v f flat
  have same : ∀ e ∈ H, Angular.incident a b v e → (f ∘ g) (c e) = (f ∘ g) (d e) := by
    intro e he touch
    by_cases hl : e ∈ L
    · exact flat e hl touch
    exact congrArg f (idn.pin e ⟨he,hl⟩)
  obtain ⟨z,edges,gaps⟩ := wit.around v (f ∘ g) same
  exact ⟨z,fun e he ↦ edges e (sub he),gaps⟩

end GroupOptimization.GeneralDeltaIP.Carve
