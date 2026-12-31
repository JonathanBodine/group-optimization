import GeneralDeltaIP.CutReduction.Bits

/-! # The low scope of a corner

Keep the vertices whose singleton transfers are outside the high
subgroup. The scope sees both bits precisely when the trace is low.
This also works when two or more positions read the same vertex.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing.CutReduction

open Finset Corner
open scoped Classical

variable {V I G : Type} [DecidableEq V] [AddCommGroup G]
variable {T : TransferTable G} {c : Fin 3 → V} {X Y : Finset V}

def low (T : TransferTable G) (c : Fin 3 → V) : Finset V :=
  (univ.filter (fun j ↦ basis j ∉ T.high)).image c

theorem low_size (T : TransferTable G) (c : Fin 3 → V) : (low T c).card ≤ 3 := by
  unfold low
  exact card_image_le.trans ((card_filter_le ..).trans (by simp))

theorem mem_low {v : V} : v ∈ low T c ↔ ∃ j, basis j ∉ T.high ∧ c j = v := by
  simp [low]

theorem high_of_miss (h : ∀ v ∈ low T c, v ∉ X) : trace c X ∈ T.high := by
  rw [read_sum]
  apply T.high.sum_mem
  intro j hj
  by_contra outside
  exact h (c j) (mem_low.mpr ⟨j, outside, rfl⟩) (mem_picked.mp hj)

theorem changes_of_low (h : trace c X ∉ T.high) : Changes (low T c) X := by
  have hit : ∃ v ∈ low T c, v ∈ X := by
    by_contra! miss
    exact h (high_of_miss miss)
  obtain ⟨v, hv, hx⟩ := hit
  by_contra no
  apply h
  rw [read_compl]
  apply T.high.neg_mem
  apply T.high.sum_mem
  intro j hj
  by_contra outside
  exact no ⟨v, hv, c j, mem_low.mpr ⟨j, outside, rfl⟩, hx,
    fun hj' ↦ (mem_compl.mp hj) (mem_picked.mpr hj')⟩

theorem low_of_changes (h : Changes (low T c) X) : trace c X ∉ T.high := by
  obtain ⟨x, hx, y, hy, yes, no⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_low.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_low.mp hy
  have single {S : Finset (Fin 3)} {p : Fin 3} (hp : p ∈ S) (size : S.card ≤ 1) :
      S = {p} := by
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hp) (by simpa using size)).symm
  by_cases small : (picked c X).card ≤ 1
  · rw [read_sum, single (mem_picked.mpr yes) small, sum_singleton]
    exact hi
  have other : (picked c X)ᶜ.card ≤ 1 := by
    rw [card_compl, Fintype.card_fin]
    omega
  have off : j ∈ (picked c X)ᶜ := mem_compl.mpr fun h ↦ no (mem_picked.mp h)
  rw [read_compl, single off other, sum_singleton, neg_mem_iff]
  exact hj

theorem free_diff (same : X ∩ low T c = Y ∩ low T c) :
    trace c X - trace c (X ∩ Y) ∈ T.high := by
  rw [diff]
  apply high_of_miss
  intro v hv mem
  obtain ⟨inX, outY⟩ := mem_sdiff.mp mem
  exact outY (mem_inter.mp (same ▸ (show v ∈ X ∩ low T c from mem_inter.mpr ⟨inX, hv⟩))).1

end GroupOptimization.GeneralDeltaIP.Packing.CutReduction
