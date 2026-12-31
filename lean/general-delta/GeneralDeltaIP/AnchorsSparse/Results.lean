import GeneralDeltaChallenges.AnchorsBase

/-! # Cancelling duplicate contributions to an additive test -/

namespace GroupOptimization.GeneralDeltaIP.Anchors

open Relations
open scoped Classical

theorem sparse : Sparse := by
  intro I C E _ _ _ _ c f add
  let good := {D : Set I | ∀ v : Bits C, f (masked D (v ∘ c)) = f (v ∘ c)}
  have full : Set.univ ∈ good := by
    intro v
    apply congrArg f
    funext i
    simp [masked]
  obtain ⟨D,ok,least⟩ := Set.exists_min_image good Set.ncard good.toFinite ⟨_,full⟩
  refine ⟨D,?_,ok⟩
  let key (i : D) := (c i.val, f (Pi.single i.val 1))
  have inj : Function.Injective key := by
    intro i j eq
    have eqc : c i.val = c j.val := congrArg Prod.fst eq
    have eqf : f (Pi.single i.val 1) = f (Pi.single j.val 1) := congrArg Prod.snd eq
    apply Subtype.ext
    by_contra ne
    let D' := D \ {i.val,j.val}
    have sub : D' ⊂ D :=
      ⟨Set.sdiff_subset, fun h ↦ (h i.property).2 (by simp)⟩
    apply (Set.ncard_lt_ncard sub).not_ge
    apply least
    intro v
    rw [← ok v]
    have agree : f (Pi.single i.val (v (c i.val))) = f (Pi.single j.val (v (c j.val))) := by
      rw [eqc]
      rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (v (c j.val)) with e | e
      · simp [e]
      · rw [e,eqf]
    have swap : masked D' (v ∘ c) + Pi.single j.val (v (c j.val)) =
        masked D (v ∘ c) + Pi.single i.val (v (c i.val)) := by
      funext x
      by_cases xi : x = i.val
      · subst x
        simp [masked,D',i.property,ne,show ∀ y : ZMod 2, y + y = 0 by decide]
      by_cases xj : x = j.val
      · subst x
        simp [masked,D',j.property,xi]
      simp [masked,D',xi,xj]
    have image := congrArg f swap
    rw [add,add,agree] at image
    exact add_right_cancel image
  simpa [Fintype.card_prod, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using
    Fintype.card_le_of_injective key inj

end GroupOptimization.GeneralDeltaIP.Anchors
