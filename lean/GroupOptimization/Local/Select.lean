module

public import GroupOptimization.Local.Fixed

/-!
# Choosing switches that increase the forbidden set

At the terminal member Y choose a forbidden label with as few nondefaults as
possible. Any nonempty reversion then avoids the old forbidden set. If the
reference tuple consists entirely of defaults, use a witness to nonrigidity.
-/

@[expose] public section

noncomputable section

namespace GroupOptimization.Positive.Local.Menu

open Finset
open scoped Classical

variable {V G ι : Type*} [DecidableEq V] [AddCommGroup G] [Fintype G] {d : ℕ}
variable {L : Finset (Finset V)} {F : Finset V → ℝ} {M : Menu V G ι d}
variable {Y : Finset V} {J : Finset ι} {α : ℝ} {Z : Finset G}

/-- Increase the number of forbidden labels by at least the number of tables
set aside, while allowing all switches at a total cost of at most |I| α. -/
theorem Valid.select (h : M.Valid L J F) (hy : Y ∈ L) (hα : 0 ≤ α)
    (hZ : 0 ∈ Z) (hap : ∀ z ∈ periods Z, z = 0)
    (hz : M.Available J Y α 0) (hn : ¬ M.Rigid J Y α) :
    ∃ (I : Finset ι) (a b : ι → G) (u : G), I.Nonempty ∧ u ∈ Z ∧
      M.Fixed J I Y u a b (I.card * α) ∧
      Z.card + I.card ≤ (enlarged Z u (fun j ↦ b j - a j) I).card := by
  let C := J.powerset.filter fun I ↦ ∃ a : ι → G,
    (∀ j ∈ J, M.Cheap j Y α (a j)) ∧
    (∀ j ∈ J, j ∉ I → a j = M.defaultLabel j Y) ∧ M.value J Y a ∈ Z
  have hstart : J ∈ C := by
    obtain ⟨a, ha, he⟩ := hz
    exact mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, a, ha,
      fun _ hj hmiss ↦ (hmiss hj).elim, he ▸ hZ⟩
  obtain ⟨I, hi, hmin⟩ := C.exists_min_image card ⟨J, hstart⟩
  obtain ⟨his, a, ha, hout, hu⟩ := mem_filter.mp hi
  replace his := mem_powerset.mp his
  rcases I.eq_empty_or_nonempty with hem | hne
  · obtain ⟨j, hj, b, hb, hdiff⟩ := not_rigid.mp hn
    have hd (i) (hi : i ∈ J) : a i = M.defaultLabel i Y := hout i hi (by simp [hem])
    have hs : ({j} : Finset ι) ⊆ J := singleton_subset_iff.mpr hj
    refine ⟨{j}, a, fun _ ↦ b, M.value J Y a, singleton_nonempty _, hu,
      fixed_of_cheap hs rfl (fun i hi _ ↦ hd i hi) (fun i hi ↦ ha i (hs hi)) ?_, ?_⟩
    · simpa using hb
    rw [card_singleton]
    exact card_enlarged_single hap (sub_ne_zero.mpr (by simpa [hd j hj] using hdiff))
  let b (j : ι) := M.defaultLabel j Y
  refine ⟨I, a, b, M.value J Y a, hne, hu,
    fixed_of_cheap his rfl hout (fun j hj ↦ ha j (his hj))
      (fun j hj ↦ h.cheap_default (his hj) hy hα), card_enlarged hu ?_⟩
  intro B hb hne' hbad
  have hsm : I \ B ⊂ I := by
    obtain ⟨j, hj⟩ := hne'
    exact ⟨sdiff_subset, fun hsub ↦ (mem_sdiff.mp (hsub (hb hj))).2 hj⟩
  have hnew : I \ B ∈ C := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (hsm.1.trans his), switch a b B, ?_, ?_, ?_⟩
    · intro j hj
      by_cases hm : j ∈ B
      · simpa [switch, hm, b] using h.cheap_default hj hy hα
      simpa [switch, hm] using ha j hj
    · intro j hj hmiss
      by_cases hm : j ∈ B
      · simp [switch, hm, b]
      have hi' : j ∉ I := fun h ↦ hmiss (mem_sdiff.mpr ⟨h, hm⟩)
      simp [switch, hm, hout j hj hi']
    unfold value
    rw [sum_switch (hb.trans his), ← add_assoc]
    exact hbad
  exact (card_lt_card hsm).not_ge (hmin _ hnew)

end GroupOptimization.Positive.Local.Menu
