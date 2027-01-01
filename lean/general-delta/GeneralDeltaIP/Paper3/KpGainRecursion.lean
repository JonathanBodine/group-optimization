import GeneralDeltaIP.Paper3.KpGainMeeting

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain

open Binary Relations Clique Signed Function
open scoped Classical


theorem region_mono {M C : Type} {k n d z w : ℕ} {T : C → Set M}
    {L : Fin n → Set (M ⊕ C)} {offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop}
    (le : z ≤ w) (region : Region T L offers d z) : Region T L offers d w := by
  obtain ⟨Γ,rank,X,size,rest⟩ := region
  exact ⟨Γ,rank,X,size.trans le,rest⟩

/-- The size of the rooted model and deletion budget depend on the number
of available coordinates and forbidden clique size. Neither depends on
how many of the original branches are to be recovered. -/
theorem stage (k t j : ℕ) : ∃ m z : ℕ, 0 < m ∧
    ∀ {M C : Type} [Fintype M] [Fintype C] {n d : ℕ} {T : C → Set M}
      {L : Fin n → Set (M ⊕ C)} {good : C → (M → Word k) → Prop}
      {proj : Space (Fin k) → Word k →ₗ[ZMod 2] Word k}
      {offers : Space (Fin k) → Fin k → C → M → ZMod 2 → Prop}
      {Γ : Space (Fin k)} {h : C → M → Word k} {p : M ⊕ C → Word k}
      {D : Fin m → Set (M ⊕ C)},
    Supply T good proj offers → Full (stars T) L →
    (∀ Δ : Space (Fin k), d < Module.finrank (ZMod 2) Δ → ¬ Saturated T good Δ t) →
    k < Module.finrank (ZMod 2) Γ + j → Valid good h → Rich T L Γ h p D →
    Region T L offers d z := by
  induction j with
  | zero =>
    refine ⟨1,0,Nat.zero_lt_one,?_⟩
    intro M C _ _ n d T L good proj offers Γ h p D _ _ _ many
    have le : Module.finrank (ZMod 2) Γ ≤ k := by
      simpa only [Module.finrank_pi,Fintype.card_fin] using Γ.finrank_le
    omega
  | succ j ih =>
    obtain ⟨m,z,pos,nextStage⟩ := ih
    let b := k * (8*needed k m)
    let u := slots (needed k m) + b + 2
    refine ⟨t + 2*u + 1,z+b,by omega,?_⟩
    intro M C _ _ n d T L good proj offers Γ h p D supply full no many valid rich
    have rank : Module.finrank (ZMod 2) Γ ≤ d := by
      by_contra! big
      exact no Γ big (rich.saturated valid (Fin.castLEEmb (by omega)))
    by_cases growMore : Grow T good L Γ m
    · obtain ⟨Δ,lt,g,q,E,vg,r⟩ := growMore
      have gt : Module.finrank (ZMod 2) Γ < Module.finrank (ZMod 2) Δ :=
        Submodule.finrank_lt_finrank_of_lt lt
      exact region_mono (Nat.le_add_right _ _) (nextStage supply full no (by omega :
        k < Module.finrank (ZMod 2) Δ + j) vg r)
    obtain ⟨e⟩ : Nonempty ((Fin u × Bool) ↪ Fin (t + 2*u + 1)) :=
      Embedding.nonempty_of_card_le (by simp; omega)
    obtain ⟨B,r,rich',root⟩ := rich.twins e
    apply region_mono (Nat.le_add_left b z)
    exact common rank supply full rich' root valid pos
      (by rw [Fintype.card_fin]; unfold u; omega)
      (by rw [Fintype.card_fin]; unfold u b; omega) growMore

end GroupOptimization.GeneralDeltaIP.Paper.S3.Kp.Gain
