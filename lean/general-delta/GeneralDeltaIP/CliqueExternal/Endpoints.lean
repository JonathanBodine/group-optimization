import GeneralDeltaIP.CliqueExternal.Price

/-! # Reading an exterior elementary word by its two endpoints -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Relations Block Function Finset
open scoped Classical

variable {E M : Type} [Fintype E] [Fintype M] {k m : ℕ} {X : Space E} {t : E → E}
    {f : Bits E →ₗ[ZMod 2] Bits M} {g : Bits E →ₗ[ZMod 2] Bits (Fin k)}
    {R Y D : Set M} {I : Set E} {S : Set (M ⊕ E)} {F : Set (Hub Y k)}
    {j₀ : F → E} {r₀ : Poles S F m → M} {L₀ : Poles S F m → Set (M ⊕ E)}

namespace ExternalRead

theorem endpoints (vis : Visible X t f g R Y) (lay : Layout X t f g R Y D I S F j₀ r₀ L₀)
    (pos : 0 < m) (y : Bits E) :
    ∃ a c, Pair.Elementary (center X (t ⁻¹' I)) y → Good r₀ D a ∧ Good r₀ D c ∧
      ∀ p u, f y ⬝ᵥ p + g y ⬝ᵥ u =
        Sum.elim (scores r₀ p u) p a + Sum.elim (scores r₀ p u) p c := by
  let j : Poles S F m := .inr (.inr ⟨0,pos⟩)
  by_cases elem : Pair.Elementary (center X (t ⁻¹' I)) y
  · obtain ⟨i,out,e⟩ := localize vis.pieces.1 elem
    have seen (v : M) (hv : v ∈ R) (nz : f y v ≠ 0) : v ∈ sees X t f R i :=
      ⟨⟨_,⟨y,e.1,rfl⟩,nz⟩,hv⟩
    by_cases first : ∃ v ∈ R, f y v ≠ 0
    · obtain ⟨v,hv,nv⟩ := first
      obtain ⟨a,ga,pa⟩ := ordinary vis lay out (seen v hv nv)
      by_cases second : ∃ w ∈ R, v ≠ w ∧ f y w ≠ 0
      · obtain ⟨w,hw,ne,nw⟩ := second
        obtain ⟨c,gc,pc⟩ := ordinary vis lay out (seen w hw nw)
        obtain ⟨eq,zero⟩ := vis.pair i y e v hv w hw ne nv nw
        refine ⟨a,c,fun _ ↦ ⟨ga,gc,fun p u ↦ ?_⟩⟩
        rw [pa,pc,eq,zero,zero_dotProduct,add_zero,pair,add_dotProduct,
          single_dotProduct,single_dotProduct,one_mul,one_mul]
      have one : Single R v (f y) := by
        refine ⟨hv,funext fun w ↦ ?_⟩
        by_cases same : w = v
        · subst w
          simp [hv,(show f y v = 1 from (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nv)]
        rw [Pi.single_eq_of_ne same]
        by_cases hw : w ∈ R
        · rw [Set.indicator_of_mem hw]
          exact by_contra fun nw ↦ second ⟨w,hw,Ne.symm same,nw⟩
        exact Set.indicator_of_notMem hw _
      have spoke : Spoke X t f g R Y i (hub Y f g y) := ⟨y,e,rfl,v,one⟩
      let h : F := ⟨_,lay.frequent i out _ spoke⟩
      refine ⟨a,.inl (.inr (.inl h)),fun _ ↦ ⟨ga,terminal _,fun p u ↦ ?_⟩⟩
      rw [pa,visible_price vis e.1.1,one.2,single_dotProduct,one_mul]
      rfl
    have zero : R.indicator (f y) = 0 := by
      funext v
      by_cases hv : v ∈ R
      · rw [Set.indicator_of_mem hv]
        exact by_contra fun nv ↦ first ⟨v,hv,nv⟩
      exact Set.indicator_of_notMem hv _
    rcases hubOnly _ _ _ _ _ _ vis i (lay.live i out) y e zero with off | ⟨a,b,ha,hb,eq⟩
    · refine ⟨.inl j,.inl j,fun _ ↦ ⟨terminal _,terminal _,fun p u ↦ ?_⟩⟩
      rw [visible_price vis e.1.1,zero,zero_dotProduct,zero_add,off,CharTwo.add_self_eq_zero]
      simp [price]
    let l : F := ⟨a,lay.frequent i out _ ha⟩
    let r : F := ⟨b,lay.frequent i out _ hb⟩
    refine ⟨.inl (.inr (.inl l)),.inl (.inr (.inl r)),
      fun _ ↦ ⟨terminal _,terminal _,fun p u ↦ ?_⟩⟩
    rw [visible_price vis e.1.1,zero,zero_dotProduct,zero_add,eq,price_add]
    rfl
  exact ⟨.inl j,.inl j,fun e ↦ (elem e).elim⟩

end ExternalRead

end GroupOptimization.GeneralDeltaIP.Clique
