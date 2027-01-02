import GroupOptimization.DeltaModularIP.Shared.Minimum.Properties
import GroupOptimization.DeltaModularIP.Shared.One.Binary

/-! # Exact low cuts of minimum obstructions

The threshold excludes descent on both projections or both sections.
The surviving full-cap shore has exact reductions by the tight product
inequalities. Equality of orders then gives exactness on the opposite shore.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

open Binary Cap Saturation

variable {D A w j : ℕ} {ι : Type} [Fintype ι] {L : Submodule ℚ (ι → ℚ)}

private theorem order_eq_of_full (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)]
    (hp : rho (project L X) = rho L) (hs : rho (sectionSpace L X) = rho L) :
    cutOrder (modTwo L) X = cutOrder L X := by
  have h := cutOrder_add_finrank_sectionSpace (modTwo L) X
  rw [(project_of_rho_eq L X hp).1, ← (sectionSpace_of_rho_eq L X hs).1,
    finrank_modTwo, finrank_modTwo] at h
  exact Nat.add_right_cancel (h.trans (cutOrder_add_finrank_sectionSpace L X).symm)

/-- Excluding simultaneous descent needs only a large distance and the
bound for smaller caps. No bound on the number of labels is used here. -/
theorem cut_of_large_distance
    (hD : 2 ≤ D) (hA : ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)),
      rho M < D → d₂ M ≤ A)
    (he : rho L = D) (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)]
    (hlarge : 2 * A + cutOrder L X < d₂ L) : Cut D L X := by
  classical
  have hc :
      (rho (project L X) = D ∧ rho (sectionSpace L X) = D ∧
        rho (project L Xᶜ) = 1 ∧ rho (sectionSpace L Xᶜ) = 1) ∨
      (rho (project L Xᶜ) = D ∧ rho (sectionSpace L Xᶜ) = D ∧
        rho (project L X) = 1 ∧ rho (sectionSpace L X) = 1) := by
    have hd := descent_alternative L X (by omega)
    rw [he] at hd
    rcases hd with ⟨hp, hq⟩ | ⟨hs, ht⟩ | h
    · have := hA _ hp
      have := hA _ hq
      have := d₂_le_project_add_cutOrder L X
      omega
    · have := hA _ hs
      have := hA _ ht
      have := d₂_le_sectionSpace_add_cutOrder L X
      omega
    · exact h
  have ho : cutOrder (modTwo L) X = cutOrder L X := by
    rcases hc with ⟨hp, hs, _⟩ | ⟨hp, hs, _⟩
    · exact order_eq_of_full X (hp.trans he.symm) (hs.trans he.symm)
    · simpa only [cutOrder_compl] using
        order_eq_of_full Xᶜ (hp.trans he.symm) (hs.trans he.symm)
  obtain ⟨hs, hp⟩ := One.exact_of_order_eq L X ho
  obtain ⟨ht, hq⟩ := One.exact_of_order_eq L Xᶜ (by simpa only [cutOrder_compl] using ho)
  refine ⟨ho, hp, hs, hq, ht, ?_⟩
  rw [hp, hs, hq, ht]
  rcases hc with ⟨p, s, q, t⟩ | ⟨q, t, p, s⟩
  · exact .inl ⟨p, s, q, t, regular_modTwo_of_atMost_one (rho_le_iff.mp q.le),
      regular_modTwo_of_atMost_one (rho_le_iff.mp t.le)⟩
  · exact .inr ⟨q, t, p, s, regular_modTwo_of_atMost_one (rho_le_iff.mp p.le),
      regular_modTwo_of_atMost_one (rho_le_iff.mp s.le)⟩

/-- The same threshold works simultaneously for every cut of width at
most `w`. It allows for both projection rank losses before proving exactness. -/
theorem Minimal.low_cuts (hm : Minimal D j L)
    (hD : 2 ≤ D) (hA : ∀ {κ : Type} [Fintype κ] (M : Submodule ℚ (κ → ℚ)),
      rho M < D → d₂ M ≤ A)
    (hj : 2 * (2 * A + w + 2 * Nat.log 2 D) < j) :
    rho L = D ∧ ∀ (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)],
      cutOrder (modTwo L) X ≤ w → Cut D L X := by
  have hc : j ≤ 2 * d₂ L := hm.2.1.trans (regularCost_le_twice_regularDistance _)
  have he : rho L = D := by
    rcases hm.1.eq_or_lt with he | hl
    · exact he
    · have := hA _ hl
      omega
  refine ⟨he, ?_⟩
  intro X _ _ hx
  have ho := LowCut.order_le (show LowCut w L X from .inr hx) hm.1
  exact cut_of_large_distance hD hA he X (by omega)

/-- At every fixed width, all sufficiently costly minimum witnesses have
the full cap and exact reductions across every low binary cut. -/
theorem obstructions :
    ¬ BoundedDistance →
    ∃ D A : ℕ, 2 ≤ D ∧ ¬ BoundedDistanceAt D ∧
      (∀ d : ℕ, 1 ≤ d → d < D → BoundedDistanceAt d) ∧
      (∀ {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), rho L < D → d₂ L ≤ A) ∧
      (∀ j : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)), Minimal D j L) ∧
      (∀ (w j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
        Minimal D j L → 2 * (2 * A + w + 2 * Nat.log 2 D) < j →
        rho L = D ∧ ∀ (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)],
          cutOrder (modTwo L) X ≤ w → Cut D L X) := by
  intro h
  obtain ⟨D, A, hD, hb, hprev, hA⟩ := least_unbounded h
  refine ⟨D, A, hD, hb, hprev, hA, exists_minimal hb, ?_⟩
  intro w j ι _ L hm hj
  exact hm.low_cuts hD hA hj

end GroupOptimization.DeltaModularIP.Shared.Minimum

/-! # One shore bound for the whole obstruction family

At width `w`, sufficiently high thresholds force an exact cut. At smaller
thresholds the whole label count is bounded by the minimum count at the
transition threshold. These counts increase weakly with the threshold,
so taking their maximum with the regular-shore bound preserves monotonicity.
-/

set_option autoImplicit false

namespace GroupOptimization.DeltaModularIP.Shared.Minimum

open Binary Cap Saturation Triangular

variable {D j k : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Submodule ℚ (ι → ℚ)} {M : Submodule ℚ (κ → ℚ)}

theorem Minimal.card_le (hL : Minimal D j L) (hM : Minimal D k M) (h : j ≤ k) :
    Fintype.card ι ≤ Fintype.card κ :=
  hL.2.2 M hM.1 (h.trans hM.2.1)

theorem Controlled.dual {U : Submodule (ZMod 2) (ι → ZMod 2)} {g : ℕ → ℕ}
    (h : Controlled U g) : Controlled (Binary.dual U) g := by
  intro X
  rw [cutOrder_dual]
  exact h X

/-- Whichever shore has cap one, the smaller shore satisfies the same bound. -/
private theorem bound_of_cut {g : ℕ → ℕ}
    (hs : ∀ (X : Set ι) [Fintype X], AtMost (sectionSpace L X) 1 →
      Regular (project (modTwo L) X) →
      sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
      sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ) →
      Nat.card X ≤ g (cutOrder L X))
    (X : Set ι) [Fintype X] [Fintype ↥(Xᶜ : Set ι)] (hc : Cut D L X) :
    min (Nat.card X) (Nat.card ↥(Xᶜ : Set ι)) ≤ g (cutOrder (modTwo L) X) := by
  obtain ⟨ho, _, hx, _, hy, h⟩ := hc
  rw [ho]
  rcases h with ⟨_, _, _, hb, hr, _⟩ | ⟨_, _, _, hb, hr, _⟩
  · apply (min_le_right _ _).trans
    have h' := hs Xᶜ (rho_le_iff.mp hb.le) hr hy (by rw [compl_compl]; exact hx)
    rwa [cutOrder_compl] at h'
  · exact (min_le_left _ _).trans (hs X (rho_le_iff.mp hb.le) hr hx hy)

/-- The minimum label count as a monotone function of the cost threshold. -/
private theorem count_bound
    (hex : ∀ j : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)), Minimal D j L) :
    ∃ n : ℕ → ℕ, Monotone n ∧
      ∀ (j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)),
        Minimal D j L → Fintype.card ι ≤ n j := by
  have h (j : ℕ) : ∃ n : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
      Minimal D j L ∧ Fintype.card ι = n := by
    obtain ⟨ι, i, L, hm⟩ := hex j
    exact ⟨_, ι, i, L, hm, rfl⟩
  choose n hn using h
  refine ⟨n, ?_, ?_⟩
  · intro j k hj
    obtain ⟨ι, i, L, hl, he⟩ := hn j
    obtain ⟨κ, m, M, hm, hf⟩ := hn k
    rw [← he, ← hf]
    exact hl.card_le hm hj
  · intro j ι i L hl
    obtain ⟨κ, m, M, hm, hf⟩ := hn j
    exact (hl.card_le hm le_rfl).trans_eq hf

theorem obstructionFamily_of_shore (h : (
    ∀ D : ℕ, ∃ g : ℕ → ℕ, Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ (j : ℕ) {ι : Type} [Fintype ι] (L : Submodule ℚ (ι → ℚ)), Minimal D j L →
      ∀ (X : Set ι) [Fintype X], AtMost (sectionSpace L X) 1 →
        Regular (project (modTwo L) X) →
        sectionSpace (modTwo L) X = modTwo (sectionSpace L X) →
        sectionSpace (modTwo L) Xᶜ = modTwo (sectionSpace L Xᶜ) →
        Nat.card X ≤ g (cutOrder L X))) :
    ¬ BoundedDistance →
      ∃ (D : ℕ) (g : ℕ → ℕ), 2 ≤ D ∧ Monotone g ∧ (∀ t, 0 < g t) ∧
      ∀ k : ℕ, ∃ (ι : Type) (_ : Fintype ι) (L : Submodule ℚ (ι → ℚ)),
        Minimal D (2 * k) L ∧
        ∀ U ∈ ({modTwo L, dual (modTwo L)} : Set (Submodule (ZMod 2) (ι → ZMod 2))),
          k ≤ regularDistance U ∧ tau U ≤ Nat.log 2 D ∧ Controlled U g := by
  classical
  intro hbad
  obtain ⟨D, A, hD, _, _, _, hex, hcut⟩ := obstructions hbad
  obtain ⟨g, hg, hpos, hs⟩ := h D
  obtain ⟨n, hn, hnum⟩ := count_bound hex
  let b (w : ℕ) := 2 * (2 * A + w + 2 * Nat.log 2 D)
  have hb : Monotone b := by
    intro w v hv
    unfold b
    omega
  let G (w : ℕ) := max (g w) (n (b w))
  have hG : Monotone G := fun _ _ hle ↦ max_le_max (hg hle) (hn (hb hle))
  refine ⟨D, G, hD, hG, fun w ↦ (hpos w).trans_le (le_max_left _ _), ?_⟩
  intro k
  obtain ⟨ι, i, L, hm⟩ := hex (2 * k)
  have hd : k ≤ regularDistance (modTwo L) := by
    have := hm.2.1.trans (regularCost_le_twice_regularDistance _)
    omega
  have ht := tau_modTwo_le_log (rho_le_iff.mp hm.1)
  have hc : Controlled (modTwo L) G := by
    intro X
    let w := cutOrder (modTwo L) X
    rcases le_or_gt (2 * k) (b w) with hsmall | hlarge
    · have hx : Nat.card X ≤ Nat.card ι :=
        Nat.card_le_card_of_injective (Subtype.val : X → ι) Subtype.val_injective
      rw [Nat.card_eq_fintype_card (α := ι)] at hx
      exact (min_le_left _ _).trans
        (hx.trans (((hnum _ L hm).trans (hn hsmall)).trans (le_max_right _ _)))
    · have hX := (hcut w _ L hm hlarge).2 X le_rfl
      exact (bound_of_cut (hs _ L hm) X hX).trans (le_max_left _ _)
  refine ⟨ι, i, L, hm, ?_⟩
  intro U hU
  rcases Set.mem_insert_iff.mp hU with rfl | hU
  · exact ⟨hd, ht, hc⟩
  rw [Set.mem_singleton_iff.mp hU, regularDistance_dual, tau_dual]
  exact ⟨hd, ht, hc.dual⟩

end GroupOptimization.DeltaModularIP.Shared.Minimum
