import GeneralDeltaChallenges.Paper3Attachment
import GeneralDeltaIP.SparseRepair.Basic

/-! # The factor three for simultaneous parity repair -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Module
open scoped Classical

variable {E I : Type} [Fintype E]

theorem deficit_balance (U R : Space E) :
    deficit U R + finrank (ZMod 2) R = deficit R U + finrank (ZMod 2) U := by
  rw [deficit_eq_sup, deficit_eq_sup, sup_comm R,
    Nat.sub_add_cancel (Submodule.finrank_mono le_sup_right),
    Nat.sub_add_cancel (Submodule.finrank_mono le_sup_left)]

theorem pin_arithmetic {x y a b u r s : ℕ}
    (h₀ : x + r = a + u) (h₁ : y + s = b + u) (h₂ : r ≤ s + 3) (h₃ : b < a) :
    y ≤ x + 2 := by omega

/-- Each violated equation consumes a dimension of the comparison
modulo the input. Of the at most three dimensions pinned, at most two
can therefore be lost from the intersection with the input. -/
theorem sharp_pinning (U R : Space E) (F : Set (Bits E →ₗ[ZMod 2] ZMod 2))
    (hR : Regular R) (hF : ∀ f ∈ F, SparseEquation 3 f ∧ U ≤ LinearMap.ker f) :
    ∃ W : Space E, Regular W ∧ (∀ f ∈ F, W ≤ LinearMap.ker f) ∧
      deficit U W ≤ deficit U R + 2 * deficit R U ∧ deficit W U ≤ deficit R U := by
  induction hn : deficit R U using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    by_cases hall : ∀ f ∈ F, R ≤ LinearMap.ker f
    · exact ⟨R, hR, hall, Nat.le_add_right _ _, hn.le⟩
    push Not at hall
    obtain ⟨f, hf, hbad⟩ := hall
    obtain ⟨⟨S, hs, hw⟩, hu⟩ := hF f hf
    have hv : pin R S ≤ LinearMap.ker f :=
      fun x hx ↦ LinearMap.mem_ker.mpr (hw x (mem_pin.mp hx).2)
    have hlt := (deficit_lt_of_constraint (pin_le R S) hv hu hbad).trans_eq hn
    have hdrop : finrank (ZMod 2) R ≤ finrank (ZMod 2) (pin R S) + 3 := by
      let p := restrictCoords (ZMod 2) (S : Set E)
      have h := finrank_map_add_finrank_inf_ker R p
      have hle : finrank (ZMod 2) (R.map p) ≤ S.card := by
        simpa using (R.map p).finrank_le
      change finrank (ZMod 2) (R.map p) + finrank (ZMod 2) (pin R S) = _ at h
      omega
    have hcost : deficit U (pin R S) ≤ deficit U R + 2 := by
      exact pin_arithmetic (deficit_balance U R) (deficit_balance U (pin R S)) hdrop
        (hlt.trans_eq hn.symm)
    obtain ⟨W, hw, hall, hu, hr⟩ := ih _ hlt (pin R S) (hR.pin S) rfl
    exact ⟨W, hw, hall, by omega, by omega⟩

theorem parity_repair (U : Space E) (m : I → ℕ) (a : ∀ i, Fin (m i) → E)
    (hs : ∀ i, m i ≤ 3) (he : parityConstraints m a U) :
    ∃ W : Space E, Regular W ∧ parityConstraints m a W ∧
      distance U W ≤ 3 * regularDistance U := by
  let f (i : I) : Bits E →ₗ[ZMod 2] ZMod 2 := ∑ j, LinearMap.proj (a i j)
  have apply (i : I) (x : Bits E) : f i x = ∑ j, x (a i j) := by
    simp [f, LinearMap.sum_apply]
  have tests : ∀ g ∈ Set.range f, SparseEquation 3 g ∧ U ≤ LinearMap.ker g := by
    rintro _ ⟨i, rfl⟩
    refine ⟨⟨Finset.univ.image (a i), ?_, ?_⟩, fun x hx ↦
      LinearMap.mem_ker.mpr ((apply i x).trans (he i x hx))⟩
    · exact Finset.card_image_le.trans (by simpa using hs i)
    intro x zero
    rw [apply]
    exact Finset.sum_eq_zero fun j _ ↦ zero _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  obtain ⟨R, hR, hn⟩ := exists_closest U
  obtain ⟨W, hw, h, hu, hr⟩ := sharp_pinning U R _ hR tests
  refine ⟨W, hw, fun i x hx ↦ ?_, ?_⟩
  · rw [← apply]
    exact LinearMap.mem_ker.mp (h _ (Set.mem_range_self i) hx)
  rw [← hn, distance_eq_max_deficit, distance_eq_max_deficit]
  omega

end GroupOptimization.GeneralDeltaIP.Paper.S3
