import GeneralDeltaIP.ImplicationPins.Pairs

/-! # A bounded set of pins controlling every improving motion -/

namespace GroupOptimization.GeneralDeltaIP.Stable.Motion

open Finset
open scoped Classical
open GroupOptimization.Positive CongruencySubmodular

variable {V H : Type} [Fintype V] [AddCommGroup H] [Fintype H]
    {R : Rules V} {Q M : Finset V}

/-- Within the positive part of a disjoint pair, every forward set is safe. -/
private theorem hit_forward (p : pair R Q M) (sep : Disjoint Q M)
    (a : V → ℤ) (l : V → H)
    (zero : ∀ S, safe R S → ∑ i ∈ S, l i = 0 → ∑ i ∈ S, a i ≤ 0) :
    ∃ T : Finset V, T ⊆ Q ∧ T.card ≤ 12 * (Fintype.card H - 1) ∧
      ∀ S ⊆ Q, forward R S → Disjoint S T → ∑ i ∈ S, a i ≤ 0 := by
  let L := univ.filter fun S ↦ S ⊆ Q ∧ forward R S
  let F := fun S : Finset V ↦ ((∑ i ∈ S, a i : ℤ) : ℝ)
  have mem (S) : S ∈ L ↔ S ⊆ Q ∧ forward R S :=
    ⟨fun h ↦ (mem_filter.mp h).2, fun h ↦ mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have ring : RingFamily L := by
    constructor
    · intro S hs U hu
      obtain ⟨s, fs⟩ := (mem S).mp hs
      obtain ⟨u, fu⟩ := (mem U).mp hu
      exact (mem _).mpr ⟨union_subset s u, fs.union fu⟩
    · intro S hs U hu
      obtain ⟨s, fs⟩ := (mem S).mp hs
      exact (mem _).mpr ⟨inter_subset_left.trans s, fs.inter ((mem U).mp hu).2⟩
  have empty : ∅ ∈ L := (mem _).mpr (by simp [forward])
  have sm : Supermodular L F := by
    intro S U _ _
    simp only [Pi.neg_apply, F, ← neg_add, ← Int.cast_add]
    rw [add_comm (∑ i ∈ S ∩ U, a i), sum_union_inter]
  have nonpos (S) (hs : S ∈ L) (hz : ∑ i ∈ S, l i = 0) : F S ≤ 0 := by
    obtain ⟨sub, fs⟩ := (mem S).mp hs
    have ok : safe R S := ⟨fs, fun i j e hi hj ↦
      disjoint_left.mp sep (sub hj) (p.2.2 i j e (sub hi))⟩
    exact Int.cast_nonpos.mpr (zero S ok hz)
  obtain ⟨T, size, hit⟩ := positiveTransversal V H L F l ring empty sm (by simp [F]) nonpos
  refine ⟨T ∩ Q, inter_subset_right, (card_le_card inter_subset_left).trans size, ?_⟩
  intro S sub fs dis
  by_contra! pos
  obtain ⟨i, hi⟩ := hit S ((mem S).mpr ⟨sub, fs⟩) (Int.cast_pos.mpr pos)
  obtain ⟨hs, ht⟩ := mem_inter.mp hi
  exact disjoint_left.mp dis hs (mem_inter.mpr ⟨ht, sub hs⟩)

theorem controls : Controls := by
  intro V H _ _ _ R a l nonneg zero
  obtain ⟨Q, M, p, sep, opt⟩ := maximum_pair R a
  obtain ⟨T, sub, size, hit⟩ := hit_forward p sep a l zero
  refine ⟨T, sub.trans p.1.1, size, ?_⟩
  intro P N q dis
  have meet := hit (P ∩ Q) inter_subset_right (q.1.inter p.1)
    (Disjoint.mono_left inter_subset_left dis)
  have cost := nonneg _ (q.2.1.inter p.2.1)
  have join := opt _ _ (q.union p)
  have modsum (U W : Finset V) :
      (∑ i ∈ U ∪ W, a i) + (∑ i ∈ U ∩ W, a i) = (∑ i ∈ U, a i) + ∑ i ∈ W, a i :=
    sum_union_inter
  have pos := modsum P Q
  have neg := modsum N M
  omega

end GroupOptimization.GeneralDeltaIP.Stable.Motion
