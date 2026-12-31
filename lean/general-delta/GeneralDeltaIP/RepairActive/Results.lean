import GeneralDeltaChallenges.RepairInterval
import GeneralDeltaIP.RepairBasics.Results

/-! # Active output coordinates on short projected words -/

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Relations Block Binary Function Finset
open scoped Classical

/-- Group the live coordinates by the output word witnessing activity.
Each nonempty fiber lies in the support of one short word. -/
theorem smallActive : SmallActive := by
  intro I _ W O m r rank short
  let A := live W ∩ O
  let P := project W O
  choose x mem hit bound using fun i : A ↦ short i i.property
  let f : A → P := fun i ↦ ⟨_, mem_project.mpr ⟨x i, mem i, rfl⟩⟩
  have card : Fintype.card P ≤ 2^r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
    exact Nat.pow_le_pow_right (by decide) rank
  have small (p : P) : Fintype.card {i : A // f i = p} ≤ m := by
    cases isEmpty_or_nonempty {i : A // f i = p} with
    | inl => simp
    | inr h =>
      obtain ⟨i, rfl⟩ := h.some
      let S := support (x i) ∩ O
      have incl (j : {j : A // f j = f i}) : j.val.val ∈ S := by
        have eq : x j.val j.val = x i j.val :=
          congrArg (fun t : P ↦ t.val ⟨j.val, j.val.property.2⟩) j.property
        exact ⟨fun miss ↦ hit j.val (eq.trans miss), j.val.property.2⟩
      let g : {j : A // f j = f i} → S := fun j ↦ ⟨_, incl j⟩
      have inj : Injective g := fun _ _ eq ↦
        Subtype.ext (Subtype.ext (congrArg (fun z : S ↦ z.val) eq))
      have count : S.ncard ≤ m := bound i
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at count
      exact (Fintype.card_le_of_injective g inj).trans count
  change A.ncard ≤ _
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
    Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm, Fintype.card_sigma]
  calc
    _ ≤ ∑ _p : P, m := sum_le_sum fun p _ ↦ small p
    _ = m * Fintype.card P := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left m card

/-- A word through the chosen coordinate with minimum support on K is
atomic there. A proper subword or its difference would improve the minimum. -/
theorem smallOnPins : SmallOnPins := by
  rintro I _ V O K H m detect sub short i ⟨⟨z, hz, hit⟩, _⟩
  let F := {x : Bits I | x ∈ center V H ∧ x i ≠ 0}
  obtain ⟨x, ⟨hx, nz⟩, least⟩ := Set.exists_min_image F (size K) F.toFinite ⟨z, hz, hit⟩
  obtain ⟨mem, pins⟩ := mem_cut.mp hx
  refine ⟨x, hx, nz, short x ⟨mem, fun zero ↦ nz (congrFun (detect x mem zero) i), ?_⟩⟩
  intro y hy nonzero inc
  have pinY : zeroOn H y := by
    intro j hj
    exact by_contra fun ne ↦ (inc ⟨ne, sub hj⟩).1 (pins j hj)
  have miss : y i ≠ 0 := by
    intro zero
    have strict : support (x-y) ∩ K ⊂ support x ∩ K := by
      constructor
      · rintro j ⟨diff, hj⟩
        refine ⟨?_, hj⟩
        intro absent
        have off : y j = 0 := by_contra fun ne ↦ (inc ⟨ne, hj⟩).1 absent
        exact diff (sub_eq_zero.mpr (absent.trans off.symm))
      intro backwards
      apply nonzero
      intro j hj
      by_contra active
      have same : x j = y j := (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b)
        _ _ (inc ⟨active, hj⟩).1 active
      exact (backwards (inc ⟨active, hj⟩)).1 (sub_eq_zero.mpr same)
    exact (Set.ncard_lt_ncard strict).not_ge (least (x-y)
      ⟨(center V H).sub_mem hx (mem_cut.mpr ⟨hy, pinY⟩), by simpa [zero] using nz⟩)
  have rev : support x ∩ K ⊆ support y ∩ K := by
    by_contra bad
    exact (Set.ncard_lt_ncard ⟨inc, bad⟩).not_ge (least y ⟨mem_cut.mpr ⟨hy, pinY⟩, miss⟩)
  intro j hj
  by_cases off : y j = 0
  · exact off.trans (Eq.symm (by_contra fun ne ↦ (rev ⟨ne, hj⟩).1 off))
  exact (by decide : ∀ a b : ZMod 2, a ≠ 0 → b ≠ 0 → a = b) _ _ off (inc ⟨off, hj⟩).1

end GroupOptimization.GeneralDeltaIP.PairRepair
