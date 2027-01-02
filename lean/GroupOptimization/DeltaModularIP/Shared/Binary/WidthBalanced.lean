import GroupOptimization.DeltaModularIP.Shared.Minimum.ShoreAndMinimumAssembly
import GroupOptimization.DeltaModularIP.Shared.Three.Estimate

/-! # Finding a balanced cut in a rooted binary layout -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι : Type} [Field K] [Fintype ι] {U : Submodule K (ι → K)}
  {w : ℕ} {S : Set ι}

private theorem card_union_le (S T : Set ι) :
    Nat.card ↥(S ∪ T : Set ι) ≤ Nat.card S + Nat.card T := by
  rw [← Nat.card_sum]
  let f : S ⊕ T → ↥(S ∪ T : Set ι) :=
    Sum.elim (fun i ↦ ⟨i, Or.inl i.property⟩) (fun i ↦ ⟨i, Or.inr i.property⟩)
  apply Nat.card_le_card_of_surjective f
  rintro ⟨x, hx | hx⟩
  · exact ⟨.inl ⟨x, hx⟩, rfl⟩
  · exact ⟨.inr ⟨x, hx⟩, rfl⟩

/-- If this subtree is too large to be balanced, one of its two children
still has at least a third of all labels. A leaf cannot be too large. -/
theorem Layout.balanced (h : Layout U w S) (hn : 2 ≤ Nat.card ι)
    (hs : Nat.card ι ≤ 3 * Nat.card S) :
    ∃ X : Set ι, cutOrder U X ≤ w ∧
      Nat.card ι ≤ 3 * min (Nat.card X) (Nat.card ↥(Xᶜ : Set ι)) := by
  induction h with
  | @leaf S hl hc =>
    have := Three.labels S
    exact ⟨S, hc, by omega⟩
  | @fork S T _ _ _ hc ih it =>
    have := Three.labels (S ∪ T)
    have := card_union_le S T
    by_cases hS : Nat.card ι ≤ 3 * Nat.card S
    · exact ih hS
    by_cases hT : Nat.card ι ≤ 3 * Nat.card T
    · exact it hT
    exact ⟨S ∪ T, hc, by omega⟩

theorem balanced_cut (U : Submodule K (ι → K)) (hn : 2 ≤ Nat.card ι) :
    ∃ S : Set ι, cutOrder U S ≤ branchWidth U ∧
      Nat.card ι ≤ 3 * min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι)) := by
  apply Layout.balanced (branchAtMost_width U) hn
  rw [Nat.card_congr (Equiv.Set.univ ι)]
  omega

theorem card_le_three_mul_of_controlled (U : Submodule (ZMod 2) (ι → ZMod 2))
    (g : ℕ → ℕ) (hg : Monotone g) (hp : ∀ w, 0 < g w) (hc : Minimum.Controlled U g) :
    Nat.card ι ≤ 3 * g (branchWidth U) := by
  by_cases hn : 2 ≤ Nat.card ι
  · obtain ⟨S, hs, hb⟩ := balanced_cut U hn
    exact hb.trans (Nat.mul_le_mul_left _ ((hc S).trans (hg hs)))
  · have := hp (branchWidth U)
    omega

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Monotonicity of branch-width under projection and section -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

variable {K ι κ : Type} [Field K] [Fintype ι] {U : Submodule K (ι → K)}
  {V : Submodule K (κ → K)}

theorem branchWidth_project_le (U : Submodule K (ι → K)) (S : Set ι) :
    branchWidth (project U S) ≤ branchWidth U := by
  classical
  exact branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U)
    Subtype.val_injective (fun X ↦ cutOrder_project_le U S X))

theorem branchWidth_section_le (U : Submodule K (ι → K)) (S : Set ι) :
    branchWidth (sectionSpace U S) ≤ branchWidth U := by
  classical
  exact branchWidth_le_of_layout (Layout.preimage (branchAtMost_width U)
    Subtype.val_injective (fun X ↦ cutOrder_section_le U S X))

theorem branchWidth_minor_le (h : Minor U V) : branchWidth V ≤ branchWidth U := by
  induction h with
  | refl => exact le_rfl
  | @project κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (branchWidth_project_le V S).trans ih
  | @sectionSpace κ V h S ih =>
    have := h.finite
    let := Fintype.ofFinite κ
    exact (branchWidth_section_le V S).trans ih

/-- Width is attained, invariant under relabelling and duality, and
monotone under minors. For at least two labels there is a balanced cut. -/
theorem branchProperties :
    open Cap Replication Saturation Triangular in
    (∀ {K ι : Type} [Field K] [Fintype ι] (U : Submodule K (ι → K)),
      BranchAtMost U (branchWidth U) ∧ branchWidth U ≤ Nat.card ι ∧
      (∀ w, branchWidth U ≤ w ↔ BranchAtMost U w) ∧
      branchWidth (dual U) = branchWidth U ∧
      (∀ {κ : Type} [Fintype κ] (e : κ ≃ ι), branchWidth (copies U e) = branchWidth U) ∧
      (∀ {κ : Type} (V : Submodule K (κ → K)), Minor U V → branchWidth V ≤ branchWidth U) ∧
      (2 ≤ Nat.card ι → ∃ S : Set ι, cutOrder U S ≤ branchWidth U ∧
        Nat.card ι ≤ 3 * min (Nat.card S) (Nat.card ↥(Sᶜ : Set ι)))) ∧
    (∀ {ι : Type} [Fintype ι] (U : Submodule (ZMod 2) (ι → ZMod 2)) (g : ℕ → ℕ),
      Monotone g → (∀ w, 0 < g w) → Minimum.Controlled U g → Nat.card ι ≤ 3 * g (branchWidth U)) := by
  refine ⟨?_, fun U g ↦ card_le_three_mul_of_controlled U g⟩
  intro K ι _ _ U
  exact ⟨branchAtMost_width U, branchWidth_le_card U, branchWidth_le_iff U, branchWidth_dual U,
    fun e ↦ branchWidth_equiv e U, fun _ h ↦ branchWidth_minor_le h, balanced_cut U⟩

end GroupOptimization.DeltaModularIP.Shared.Binary

/-! # Controlled witnesses of simultaneously large distance and width -/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Binary

open Module

/-- A distance larger than `3 * g k` requires more labels than a
controlled width-`k` layout permits. -/
theorem branchFamily :
    open Cap Replication Saturation Triangular in
    ¬ BoundedDistance →
      ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
        rho L ≤ D ∧
        ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
          k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Minimum.Controlled U g ∧ k ≤ branchWidth U := by
  intro hbad
  obtain ⟨D, g, hD, hg, hp, hex⟩ := Minimum.obstructionFamily hbad
  refine ⟨D, g, hD, hg, hp, ?_⟩
  intro k
  obtain ⟨ι, i, L, hm, hall⟩ := hex (k + 3 * g k + 1)
  refine ⟨ι, i, L, hm.1, ?_⟩
  intro U hU
  obtain ⟨hd, ht, hc⟩ := hall U hU
  refine ⟨by omega, ht, hc, ?_⟩
  by_contra! hw
  have hu : regularDistance U ≤ Nat.card ι := by
    apply (regularDistance_le_finrank U).trans
    rw [Nat.card_eq_fintype_card, ← finrank_pi (R := ZMod 2)]
    exact U.finrank_le
  have := card_le_three_mul_of_controlled U g hg hp hc
  have := hg hw.le
  omega

end GroupOptimization.DeltaModularIP.Shared.Binary
