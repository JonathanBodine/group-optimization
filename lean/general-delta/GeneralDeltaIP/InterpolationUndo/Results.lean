import GeneralDeltaChallenges.InterpolationUndo
import GeneralDeltaIP.RepairSwap.Results

/-! # Moving a binary chart back by one or two pivots -/

namespace GroupOptimization.GeneralDeltaIP.Interpolation

open Relations PairRepair
open scoped Classical

variable {J : Type} [Fintype J] {W : Space J} {D R B C : Set J}
    {v : J → Bits J} {i a : J}

private theorem pivotRows (base : IdentityRows W D v) (hi : i ∈ D) (ha : a ∉ D)
    (one : v i a = 1) :
    ∃ w, IdentityRows W (insert a (D \ {i})) w ∧
      ∀ l ∈ D \ {i}, w l = v l + v l a • v i := by
  have row := base.2 i hi
  have chart' := (swapFrame W D base.1 i hi (v i) row a ha (one ▸ one_ne_zero)).1
  let w := fun l ↦ if l = a then v i else v l + v l a • v i
  have eq (l) (hl : l ∈ D \ {i}) : w l = v l + v l a • v i :=
    ite_eq_right fun e : l = a ↦ ha (e ▸ hl.1)
  refine ⟨w, ⟨chart', ?_⟩, eq⟩
  intro l hl
  rcases hl with rfl | hl
  · rw [show w l = v i from ite_eq_left rfl]
    refine ⟨row.1, ?_⟩
    rintro k (rfl | ⟨hk, ne⟩)
    · simpa using one
    have diff : k ≠ l := fun e ↦ ha (e ▸ hk)
    rw [row.2 k hk, ite_eq_right (show k ≠ i from ne), ite_eq_right diff]
  rw [eq l hl]
  have old := base.2 l hl.1
  refine ⟨W.add_mem old.1 (W.smul_mem _ row.1), ?_⟩
  intro k hk
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases hk with rfl | ⟨hk, ne⟩
  · have diff : k ≠ l := fun e ↦ ha (e.symm ▸ hl.1)
    rw [one, mul_one, CharTwo.add_self_eq_zero, ite_eq_right diff]
  rw [row.2 k hk, ite_eq_right (show k ≠ i from ne), mul_zero, add_zero, old.2 k hk]

private theorem pivotBetween (hi : i ∈ D \ R) (ha : a ∈ R \ D) :
    Between D R (insert a (D \ {i})) := by
  refine ⟨fun l hl ↦ .inr ⟨hl.1, fun e ↦ hi.2 ((show l = i from e) ▸ hl.2)⟩,
    ?_, Set.ncard_lt_ncard ?_⟩
  · rintro l (rfl | hl)
    · exact .inr ha.1
    exact .inl hl.1
  constructor
  · rintro l ⟨rfl | hl, off⟩
    · exact (off ha.1).elim
    exact ⟨hl.1, off⟩
  intro le
  rcases (le hi).1 with e | h
  · exact hi.2 (e.symm ▸ ha.1)
  exact h.2 rfl

omit [Fintype J] in
private theorem stepBetween (first : Between D R B) (second : Between B R C) :
    Between D R C := by
  refine ⟨fun l hl ↦ second.1 ⟨first.1 hl, hl.2⟩, ?_, second.2.2.trans first.2.2⟩
  intro l hl
  exact (second.2.1 hl).elim (fun h ↦ first.2.1 h) Or.inr

theorem basisMove : BasisMove := by
  intro J _ W v D R base target diff
  obtain ⟨i, hi⟩ := diff
  have row := base.2 i hi.1
  have hit : ∃ a ∈ R \ D, v i a ≠ 0 := by
    by_contra! miss
    have zero : v i = 0 := by
      apply target.1 _ row.1
      intro a ha
      by_cases mem : a ∈ D
      · exact (row.2 a mem).trans (ite_eq_right fun eq : a = i ↦ hi.2 (eq ▸ ha))
      exact miss a ⟨ha, mem⟩
    have atI := row.2 i hi.1
    simp [zero] at atI
  obtain ⟨a, ha, nz⟩ := hit
  have one := (by decide : ∀ t : ZMod 2, t ≠ 0 → t = 1) _ nz
  obtain ⟨w, hw, eq⟩ := pivotRows base hi.1 ha.2 one
  refine ⟨i, hi, _, w, pivotBetween hi ha, hw, Set.subset_insert _ _, fun l hl ↦ ?_⟩
  rw [eq l hl, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem makeUndo : MakeUndo := by
  intro J _ W v D R X n base sub pivot
  rcases pivot with ⟨i, hi, a, ha, one, count⟩ |
    ⟨i, hi, j, hj, a, ha, b, hb, ia, ib, ja, jb, count⟩
  · obtain ⟨w, hw, eq⟩ := pivotRows base (sub hi).1 ha.2 one
    let L := {l ∈ X | v l a = 0}
    have keep (l) (hl : l ∈ L) : l ∈ D \ {i,i} := by
      have ne : l ≠ i := by
        rintro rfl
        exact one_ne_zero (one.symm.trans hl.2)
      exact ⟨(sub hl.1).1, fun h ↦ h.elim ne ne⟩
    have off (l) (hl : l ∈ D \ {i,i}) : l ∈ D \ {i} := ⟨hl.1, fun h ↦ hl.2 (.inr h)⟩
    refine ⟨i, i, _, L, w, hi, hi, pivotBetween (sub hi) ha, hw, fun l hl ↦ .inr (off l hl),
      fun _ hl ↦ hl.1, keep, count, ?_, ?_⟩
    · intro l hl
      have twice : v i + v i = 0 := funext fun _ ↦ CharTwo.add_self_eq_zero _
      rw [eq l (off l (keep l hl)), hl.2, zero_smul, twice]
    intro l hl
    rw [eq l (off l hl), add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl))
  have ji : j ≠ i := fun e ↦ one_ne_zero (ia.symm.trans (e ▸ ja))
  have ba : b ≠ a := fun e ↦ one_ne_zero (ia.symm.trans (e ▸ ib))
  let B := insert a (D \ {i})
  obtain ⟨w, hw, eq⟩ := pivotRows base (sub hi).1 ha.2 ia
  have oldJ : j ∈ D \ {i} := ⟨(sub hj).1, ji⟩
  have wj : w j = v j := by rw [eq j oldJ, ja, zero_smul, add_zero]
  have inB : j ∈ B \ R := ⟨.inr oldJ, (sub hj).2⟩
  have outB : b ∈ R \ B := ⟨hb.1, fun h ↦ h.elim ba (fun h ↦ hb.2 h.1)⟩
  obtain ⟨z, hz, next⟩ := pivotRows hw inB.1 outB.2 (show w j b = 1 by rw [wj, jb])
  let L := {l ∈ X | v l a = 1 ∧ v l b = 1}
  have keep (l) (hl : l ∈ L) : l ∈ D \ {i,j} := by
    refine ⟨(sub hl.1).1, ?_⟩
    rintro (rfl | rfl)
    · exact one_ne_zero (hl.2.2.symm.trans ib)
    exact one_ne_zero (hl.2.1.symm.trans ja)
  have off (l) (hl : l ∈ D \ {i,j}) : l ∈ D \ {i} := ⟨hl.1, fun h ↦ hl.2 (.inl h)⟩
  have mid (l) (hl : l ∈ D \ {i,j}) : l ∈ B \ {j} :=
    ⟨.inr (off l hl), fun h ↦ hl.2 (.inr h)⟩
  have formula (l) (hl : l ∈ D \ {i,j}) :
      z l = v l + (v l a • v i + v l b • v j) := by
    rw [next l (mid l hl), wj, eq l (off l hl), Pi.add_apply, Pi.smul_apply, ib,
      smul_zero, add_zero, add_assoc]
  refine ⟨i, j, _, L, z, hi, hj, stepBetween (pivotBetween (sub hi) ha) (pivotBetween inB outB),
    hz, fun l hl ↦ .inr (mid l hl), fun _ hl ↦ hl.1, keep, count, ?_, ?_⟩
  · intro l hl
    rw [formula l (keep l hl), hl.2.1, hl.2.2, one_smul, one_smul]
  intro l hl
  rw [formula l hl, add_sub_cancel_left]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (.inr rfl)))

end GroupOptimization.GeneralDeltaIP.Interpolation
