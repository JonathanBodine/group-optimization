import GeneralDeltaIP.Packing.Transfer
import GeneralDeltaIP.Sum.Basic

/-! # Removing a nonregular summand costs at least one position

The lift is arbitrary and need not be block diagonal. The left projection
has the same image with and without pinning the right coordinates. Thus we
can lift a left cycle without corrections on the right, yet still lift a
left parameter with zero right word. The right summand then survives the
active gap intact.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Triangular

open Binary Function

variable {ι κ : Type} {r : ℕ} {A : Matrix (Fin r) (ι ⊕ κ) ℤ}
  {U : Submodule (ZMod 2) (ι → ZMod 2)} {V : Submodule (ZMod 2) (κ → ZMod 2)}

theorem Lifts.restriction_inl (h : Lifts A (directSum U V))
    {C : Set (ι ⊕ κ)} (hc : C ⊆ Set.range Sum.inr) :
    Restriction A C Sum.inl U := by
  intro y
  constructor
  · intro hy
    have hm : Sum.elim y (0 : κ → ZMod 2) ∈ Binary.rowSpace A := by
      rw [h.2]
      exact mem_directSum.mpr ⟨hy, V.zero_mem⟩
    obtain ⟨t, ht⟩ := mem_rowSpace_iff.mp hm
    refine ⟨t, ?_, by rw [ht]; rfl⟩
    intro e he
    obtain ⟨j, rfl⟩ := hc he
    rw [ht]
    rfl
  · rintro ⟨t, _, rfl⟩
    exact (mem_directSum.mp (h.2 ▸ cocycle_mem A t)).1

theorem Lifts.restriction_inr (h : Lifts A (directSum U V))
    {C : Set (ι ⊕ κ)} (hc : C ⊆ Set.range Sum.inl) :
    Restriction A C Sum.inr V := by
  intro y
  constructor
  · intro hy
    have hm : Sum.elim (0 : ι → ZMod 2) y ∈ Binary.rowSpace A := by
      rw [h.2]
      exact mem_directSum.mpr ⟨U.zero_mem, hy⟩
    obtain ⟨t, ht⟩ := mem_rowSpace_iff.mp hm
    refine ⟨t, ?_, by rw [ht]; rfl⟩
    intro e he
    obtain ⟨j, rfl⟩ := hc he
    rw [ht]
    rfl
  · rintro ⟨t, _, rfl⟩
    exact (mem_directSum.mp (h.2 ▸ cocycle_mem A t)).2

variable [Fintype ι] [Fintype κ]

theorem Lifts.active_inl (h : Lifts A (directSum U V)) (hn : ¬ Regular U) :
    ∃ x t, Active A x t ∧ support x ⊆ Set.range Sum.inl ∧ cocycle A t ∘ Sum.inr = 0 := by
  have h₁ := h.restriction_inl (Set.empty_subset _)
  have h₂ := h.restriction_inl (Set.Subset.refl _)
  obtain ⟨k, X, T, hk, hl, hx, ht⟩ :=
    h₁.lift_full_list (Set.empty_subset _) h₂.vanishing_zero
  have hp : 0 < k := (Nat.pos_of_ne_zero (fun hz => hn (sigma_eq_zero_iff.mp hz))).trans_le hk
  let i : Fin k := ⟨0, hp⟩
  refine ⟨X i, T i, ⟨hl.cycle i, hl.cross i i, hl.diagonal i⟩, ?_, ?_⟩
  · intro e he
    by_contra hne
    exact he (hx i e (by simp) hne)
  · exact funext fun j => (ht i).1 _ ⟨j, rfl⟩

theorem sigma_lt_directSum (hn : ¬ Regular U) (V : Submodule (ZMod 2) (κ → ZMod 2)) :
    sigma V < sigma (directSum U V) := by
  obtain ⟨_, _, h, he⟩ := exists_optimal_full (directSum U V)
  obtain ⟨x, t, ha, hx, ht⟩ := h.active_inl hn
  exact (ha.strict_sigma (Set.Subset.refl _) (h.restriction_inr hx) ha.apart ht).trans_eq he

end GroupOptimization.GeneralDeltaIP.Triangular
