import GeneralDeltaChallenges.SwitchTriangle
import GeneralDeltaIP.SwitchCover.Results
import GeneralDeltaIP.Pair.Restrict
import GeneralDeltaIP.Binary.Projection

/-! # Removing the sparse errors of a binary triangle -/

namespace GroupOptimization.GeneralDeltaIP.Switch

open Relations Function Module Binary
open scoped Classical

variable {V : Type} [Fintype V]

private theorem weight_three {u v w : Bits V} (hu : wt u ≤ 1) (hv : wt v ≤ 1)
    (hw : wt w ≤ 1) : wt (u + v - w) ≤ 3 := by
  have sub : support (u + v - w) ⊆ support u ∪ support v ∪ support w := by
    intro i hi
    by_contra bad
    simp only [Set.mem_union,mem_support,not_or,not_not] at bad
    exact hi (by simp [bad.1.1,bad.1.2,bad.2])
  have size := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
  have := Set.ncard_union_le (support u) (support v)
  unfold wt at *
  omega

/-- Any error that survives outside the cover has odd parity there. -/
private theorem outside_one {U : Space V} {S : Set V} {x a : Bits V}
    (ha : a ∈ U) (light : wt (x-a) ≤ 1) (out : x ∉ U ⊔ Pair.onSet ⊤ S) :
    ∑ i : ↥(Sᶜ : Set V), (x-a) i = 1 := by
  have miss : ¬ support (x-a) ⊆ S := by
    intro sub
    exact out (Submodule.mem_sup.mpr ⟨a,ha,x-a,Pair.mem_onSet.mpr ⟨Submodule.mem_top,sub⟩,
      add_sub_cancel a x⟩)
  obtain ⟨i,hi,off⟩ := Set.not_subset.mp miss
  rw [Fintype.sum_eq_single (⟨i,off⟩ : ↥(Sᶜ : Set V))]
  · exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ hi
  · intro j ne
    exact by_contra fun nz ↦ ne (Subtype.ext (Set.ncard_le_one_iff_subsingleton.mp light nz hi))

theorem reduceTriangle : ReduceTriangle := by
  intro V _ U
  obtain ⟨S,small,covers⟩ := cover U 3
  refine ⟨U ⊔ Pair.onSet ⊤ S,?_,?_⟩
  · have dim : finrank (ZMod 2) (Pair.onSet ⊤ S) ≤ S.ncard := by
      rw [Pair.onSet,← finrank_sectionSpace_eq_finrank_inf_ker,
        ← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      simpa only [finrank_pi] using (sectionSpace (⊤ : Space V) S).finrank_le
    rw [show 4 * finrank (ZMod 2) U =
      finrank (ZMod 2) U + 3 * finrank (ZMod 2) U by omega]
    exact (Nat.le_add_right _ _).trans
      ((Submodule.finrank_sup_add_finrank_inf_eq U (Pair.onSet ⊤ S)).le.trans
        (Nat.add_le_add_left (dim.trans small) _))
  rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ ⟨c,hc,hz⟩
  have mem : (x-a) + (y-b) - (x+y-c) ∈ U := by
    rw [show (x-a) + (y-b) - (x+y-c) = c - (a+b) by abel]
    exact U.sub_mem hc (U.add_mem ha hb)
  have sub := covers _ mem (weight_three hx hy hz)
  have zero : ∑ i : ↥(Sᶜ : Set V), ((x-a) i + (y-b) i - (x+y-c) i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by_contra fun nz ↦ i.property (sub nz)
  by_contra! bad
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,outside_one ha hx bad.1,
    outside_one hb hy bad.2.1,outside_one hc hz bad.2.2] at zero
  exact (by decide : (1 : ZMod 2) + 1 - 1 ≠ 0) zero

end GroupOptimization.GeneralDeltaIP.Switch
