import GeneralDeltaChallenges.ExteriorRepeat

/-! # Restoring duplicate rows in sparse and laminar approximations -/

namespace GroupOptimization.GeneralDeltaIP.Exterior

open Relations PairRepair Interpolation Function

theorem distinctRows : DistinctRows := by
  classical
  intro I J _ _ f
  choose q eq using fun y : Set.range f ↦ (show ∃ j, f j = y.val from y.property)
  have inj : Injective q := by
    intro x y same
    exact Subtype.ext ((eq x).symm.trans ((congrArg f same).trans (eq y)))
  refine ⟨Set.range q, ?_, Subtype.val_injective, ?_⟩
  · rw [Set.ncard_range_of_injective inj, Nat.card_coe_set_eq]
    apply (Set.ncard_le_card _).trans
    rw [Bits, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]
  apply Set.Subset.antisymm
  · rintro _ ⟨j, rfl⟩
    exact ⟨j.val, rfl⟩
  intro y hy
  let z : Set.range f := ⟨y, hy⟩
  exact ⟨⟨q z, Set.mem_range_self z⟩, eq z⟩

theorem repeatSparse : RepeatSparse := by
  rintro I J L _ _ _ f g k sub ⟨F, dim, fit⟩
  refine ⟨F, dim, fun j _ ↦ ?_⟩
  obtain ⟨l, eq⟩ := sub (Set.mem_range_self j)
  rw [← eq]
  exact fit l (Set.mem_univ _)

theorem repeatLaminar : RepeatLaminar := by
  rintro I J L _ _ _ f g k sub ⟨h, lam, dim⟩
  choose q eq using fun j ↦ (show ∃ l, g l = f j from sub (Set.mem_range_self j))
  refine ⟨h ∘ q, fun i _ j _ ↦ lam (q i) (Set.mem_univ _) (q j) (Set.mem_univ _), ?_⟩
  apply le_trans (Submodule.finrank_mono ?_) dim
  apply Submodule.span_mono
  rintro _ ⟨j, _, rfl⟩
  exact ⟨q j, Set.mem_univ _, by simp only [Pi.sub_apply, comp_apply, eq]⟩

theorem repeatGood : RepeatGood := by
  intro J L _ _ n f q k reps good
  rcases good with sparse | laminar
  · left
    apply repeatSparse _ (CyclicTest.derivative n ∘ (f ∘ q)) k _ sparse
    rintro _ ⟨j, rfl⟩
    obtain ⟨l, eq⟩ := reps.2.symm.subset (Set.mem_range_self j)
    exact ⟨l, congrArg (CyclicTest.derivative n) eq⟩
  exact .inr (repeatLaminar f (f ∘ q) k reps.2.symm.subset laminar)

end GroupOptimization.GeneralDeltaIP.Exterior
