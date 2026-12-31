import GeneralDeltaIP.Pair.Restrict

/-! # Joins on every cut respecting the cells

The cell argument in c9bda9ed600fb6d0 uses parity to exclude a reading
of weight three. Disjoint domains as in f35400e2dce7f4c1 give simultaneous
joins by restriction of a single common map.
-/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Pair

open Function

variable {ι V C : Type} {U : Submodule (ZMod 2) (ι → ZMod 2)} {tag : ι → C}

/-- Keep the cell of one nonzero entry. Minimality forces it to contain
all the other nonzero entries as well. -/
theorem Elementary.one_cell {x : ι → ZMod 2} (hx : Elementary U x)
    (h : ∀ T : Set C, ∀ y ∈ U, (tag ⁻¹' T).indicator y ∈ U) :
    ∃ c, support x ⊆ tag ⁻¹' {c} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx.2.1
  let S := tag ⁻¹' {tag i}
  have hne : S.indicator x ≠ 0 := by
    intro he
    exact hi ((Set.indicator_of_mem (show i ∈ S from rfl) x).symm.trans (congrFun he i))
  have hs : support (S.indicator x) = S ∩ support x := by
    ext j
    by_cases hj : j ∈ S
    · simp [Function.mem_support, hj]
    · simp [Function.mem_support, hj]
  have hsub := hx.2.2 _ (h {tag i} x hx.1) hne (hs.le.trans Set.inter_subset_right)
  exact ⟨tag i, hsub.trans (hs.le.trans Set.inter_subset_left)⟩

variable [Fintype V]

theorem sum_eq_support_card (x : V → ZMod 2) :
    ∑ v, x v = (Nat.card (support x) : ZMod 2) := by
  classical
  have he : (∑ v, x v) = ∑ v : support x, x v := by
    rw [Finset.sum_set_coe (f := x)]
    apply (Finset.sum_subset (Finset.subset_univ _) _).symm
    intro v _ hv
    exact by_contra fun hn ↦ hv (Set.mem_toFinset.mpr hn)
  have h1 (v : support x) : x v = 1 :=
    (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ v.property
  rw [he, Nat.card_eq_fintype_card]
  simp [h1]

theorem support_le_two {x : V → ZMod 2} (he : ∑ v, x v = 0)
    (hb : Nat.card (support x) ≤ 3) : Nat.card (support x) ≤ 2 := by
  rw [sum_eq_support_card] at he
  by_contra hn
  rw [show Nat.card (support x) = 3 by omega] at he
  exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) he

variable {f : (ι → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)}

theorem Cells.mapping (h : Cells U tag f) : Mapping U f := by
  refine ⟨h.2.1, ?_⟩
  intro x hx
  obtain ⟨c, hc⟩ := hx.one_cell h.1
  obtain ⟨W, hw, hsub⟩ := h.2.2 c
  apply support_le_two (h.2.1 _ hx.1)
  let e : support (f x) → W := Set.inclusion (hsub x hx.1 hc)
  exact (Nat.card_le_card_of_injective e (Set.inclusion_injective _)).trans hw

theorem Cells.join (h : Cells U tag f) (T : Set C) :
    Join (U ⊓ LinearMap.ker f) (tag ⁻¹' T) :=
  h.mapping.join _ (h.1 T)

theorem cellJoins : CellJoins :=
  fun _ _ _ h ↦ ⟨h.mapping, h.join⟩

end GroupOptimization.GeneralDeltaIP.Pair
