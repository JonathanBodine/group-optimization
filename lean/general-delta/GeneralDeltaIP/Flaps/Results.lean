import GeneralDeltaIP.Flaps.Values
import GeneralDeltaIP.RepairBasics.Results

/-! # The local product and its attainable inputs under edge pins -/

namespace GroupOptimization.GeneralDeltaIP.Flaps

open Relations

theorem product : Product := by
  intro E C V _ D
  constructor
  · rintro S _ ⟨h,rfl⟩
    refine ⟨S.indicator h,?_⟩
    funext j
    change Sum.elim (physical D (S.indicator h)) (input D (S.indicator h)) j =
      (Sum.elim D.tag (owner D) ⁻¹' S).indicator (Sum.elim (physical D h) (input D h)) j
    cases j with
    | inl e => by_cases he : D.tag e ∈ S <;> simp [physical,he]
    | inr i => by_cases hi : i.val.1 ∈ S <;> simp [input,owner,hi]
  · apply top_unique
    intro z _
    exact ⟨_,⟨fun c x ↦ read D c x z,rfl⟩,(relatives D).1 z⟩
  intro c
  have bound : (owner D ⁻¹' {c}).ncard ≤ (D.nodes c \ {D.root c}).ncard := by
    apply Set.ncard_le_ncard_of_injOn (fun i : Port D ↦ i.val.2)
    · intro i hi
      rw [← show i.val.1 = c from hi]
      exact i.property
    intro i hi j hj eq
    exact Subtype.ext (Prod.ext
      ((show i.val.1 = c from hi).trans (show j.val.1 = c from hj).symm) eq)
  rw [Set.ncard_sdiff_singleton_of_mem (D.mem c)] at bound
  have := D.small c
  omega

theorem attain : Attain := by
  intro E C V D P z
  have zero (h : C → Bits V) (e) :
      both D h (.inl e) = 0 ↔ h (D.tag e) (D.a e) = h (D.tag e) (D.b e) := by
    exact (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) _ _
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨⟨h,rfl⟩,off⟩ := PairRepair.mem_cut.mp hv
    exact ⟨h,rfl,fun e he ↦ (zero h e).mp (off _ ⟨e,he,rfl⟩)⟩
  rintro ⟨h,rfl,eq⟩
  refine ⟨both D h,PairRepair.mem_cut.mpr ⟨⟨h,rfl⟩,?_⟩,rfl⟩
  rintro _ ⟨e,he,rfl⟩
  exact (zero h e).mpr (eq e he)

end GroupOptimization.GeneralDeltaIP.Flaps
