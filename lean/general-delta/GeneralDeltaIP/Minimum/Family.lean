import GeneralDeltaChallenges.Shore
import GeneralDeltaIP.Minimum.Cut
import GeneralDeltaIP.Triangular.Bounds
import GeneralDeltaIP.Triangular.Duality

/-! # One shore bound for the whole obstruction family

At width `w`, sufficiently high thresholds force an exact cut. At smaller
thresholds the whole label count is bounded by the minimum count at the
transition threshold. These counts increase weakly with the threshold,
so taking their maximum with the regular-shore bound preserves monotonicity.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Minimum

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

theorem obstructionFamily_of_shore (h : ShoreBound) : ObstructionFamily := by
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

end GroupOptimization.GeneralDeltaIP.Minimum
